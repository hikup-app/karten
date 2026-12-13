"""Packt die Kacheln des Kachelspiegels als PMTiles v3 (HTTP-Range statt ZIP-Blöcke).

Zweck
    Die App soll aus dem Spiegel nur die Kacheln holen, die sie braucht (Range-Anfragen auf
    wenige grosse Dateien), statt ganze 7x7-km-Blöcke. Dieses Skript wandelt die vorhandenen
    ZIP-Blöcke (Namen `karte-<z>-<x>-<y>` bzw. `wege-<z>-<x>-<y>`, siehe `packen.py`) in
    `karte-001.pmtiles`, `karte-002.pmtiles` ... und schreibt das Manifest v2.

Eigenständig
    Nur Standardbibliothek und `pmtiles` (protomaps, fest `pmtiles==3.8.1`); Pillow nur für die
    Stufen 8-9 der Karte (JPEG -> WebP) und das Erkennen leerer Wegkacheln. Nichts wird aus dem
    übrigen Worker importiert: Der Lauf geschieht als GitHub-Actions-Lauf im öffentlichen
    Spiegel-Repo, das WanderApp-Repo ist privat und dort nicht verfügbar.

Aufruf (aus worker/ oder im Spiegel-Repo; `--repo` ist das Repo, in das hochgeladen wird)
    # Lauf im Spiegel-Repo (so ruft ihn der Workflow `pmtiles.yml` auf):
    python pmtiles_packen.py --ebene karte --stand 2026-03-18 \\
        --manifest https://github.com/<repo>/releases/download/aktuell/manifest.json \\
        --repo <konto>/<repo> --release-tag pm-karte-2026-1 --hochladen --stufe8-9-holen
    # Lokal aus einem Ordner mit *.zip (auch Unterordner bloecke/) oder Kacheln <z>/<x>/<y>.webp:
    python -m kachelspiegel.pmtiles_packen --ebene wege --stand 2026-03-18 \\
        --quelle data/kachelspiegel-wege --aus data/pmtiles-wege

    Ebene `karte`: WebP, Stufen 8-17. Ebene `wege`: PNG, Stufen 8-17 (Stufe 18 fehlt mit
    Absicht), leere Wegkacheln fehlen (`leerWennFehlt: true`).

Ablauf (Ressourcen sparen, Spitze unter etwa 25 GB)
    1. Mit `--manifest` wird jeder Block einzeln heruntergeladen (Adresse aus dem bisherigen
       Manifest: `basis/<release>/<datei>`, SHA-256 aus dem Manifest geprüft), seine Kacheln
       werden in eine Zwischendatei je Stufe gelegt, dann wird der ZIP sofort gelöscht.
    2. Danach werden die Stufen aufsteigend nach tileId sortiert in `<ebene>-NNN.pmtiles`
       geschrieben (gleiche Kacheln nur einmal). Erreicht eine Datei `--grenze` (1,8 GB,
       GitHub erlaubt unter 2 GiB), wird sie abgeschlossen und mit `--hochladen` sofort per
       `gh release upload` ins Release `--release-tag` geladen und gelöscht.
    3. Zum Schluss geht das Manifest v2 (`karte-pm.json` / `wege-pm.json`) als Release-Datei
       ebenfalls in dieses Release. Es ist noch NICHT signiert: Der Schlüssel bleibt lokal.
    4. Lokal, einmal je Manifest (Schlüssel `worker/.karten-signatur.pem`, Token
       `worker/.kartentoken`), aus worker/:
           python -m kachelspiegel.hochladen --repo <konto>/<repo> --pm-freigeben karte \\
               --release-tag pm-karte-2026-1
       Das holt `karte-pm.json` aus dem Release, prüft es, signiert es mit `signatur.py` und
       legt `.sig` und Manifest ins Release `aktuell`. Die App sieht das Manifest erst dort.
    Skript und Workflow legt `python -m kachelspiegel.hochladen --repo <repo> --spiegel-ablegen`
    ins Spiegel-Repo (Contents-API von GitHub, ohne Klon).

Platzbedarf
    Karte etwa 17 GB, Wege etwa 2-5 GB. Zwischendateien (alle Stufen, schrumpfen mit jeder
    fertigen Stufe) + eine Teildatei (1,8 GB, dazu die temporäre Kopie des Writers 1,8 GB).
    Spitze Karte etwa 17 + 4 = 21 GB; der ZIP-Block im Download kommt mit wenigen MB dazu.
    Reihenfolge der Dateien: tileId ist stufenweise sortiert, die ersten Dateien tragen also
    die groben Stufen, die letzten Stufe 17.

Manifest-Grösse
    Je Datei steht ein Blatt-Verzeichnis-Hash je ca. 4096 Einträge im Manifest
    (`blaetter`), etwa 85 Byte je Blatt; bei 1,8 GB Karte (etwa 150'000 Einträge) rund
    40 Blätter, also 3-4 KB je Datei. Gemessen im Test `test_kachelspiegel_pmtiles.py`.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import types
import urllib.error
import urllib.request
import zipfile
import zlib
from collections.abc import Callable, Iterable, Iterator
from contextlib import contextmanager
from pathlib import Path

from pmtiles import tile as pm_tile
from pmtiles import writer as pm_writer
from pmtiles.tile import (
    Compression,
    TileType,
    deserialize_directory,
    deserialize_header,
    zxy_to_tileid,
)
from pmtiles.writer import Writer

# Läuft im Spiegel-Repo als `skripte/pmtiles_packen.py` ohne den Rest des Pakets, darum steht der
# Name hier noch einmal (wie `packen.REPO_PM`). Der Workflow übergibt ohnehin `--repo`.
REPO = "hikup-app/karten"
QUELLE = "© swisstopo"
GRENZE_BYTES = 1_800_000_000
HARTE_GRENZE = 2 * 1024**3  # GitHub: Dateien im Release unter 2 GiB
VON_ZOOM = 8
BIS_ZOOM = 17
JE_RELEASE = 900

# Schweiz, grosszügig (Länge West, Breite Süd, Länge Ost, Breite Nord).
CH_GRENZE = (5.9, 45.7, 10.6, 47.9)

# Gleiche Kopfzeilen wie app/lib/map/kachel_speicher.dart (`kachelKopf`).
KACHEL_KOPF = {"User-Agent": "ch.hikup.app", "Referer": "https://hikup-dabcf.web.app/"}
WMTS = "https://wmts.geo.admin.ch/1.0.0"
EBENEN = {
    "karte": {
        "typ": TileType.WEBP,
        "ext": "webp",
        "leer_wenn_fehlt": False,
        "url": f"{WMTS}/ch.swisstopo.pixelkarte-farbe/default/current/3857/{{z}}/{{x}}/{{y}}.jpeg",
    },
    "wege": {
        "typ": TileType.PNG,
        "ext": "png",
        "leer_wenn_fehlt": True,
        "url": f"{WMTS}/ch.swisstopo.swisstlm3d-wanderwege/default/current/3857/{{z}}/{{x}}/{{y}}.png",
    },
}
NAME = re.compile(r"^(karte|wege)-(\d+)-(\d+)-(\d+)$")

Kachel = tuple[int, int, int, bytes]


# ---------------------------------------------------------------------------
# Quellen
# ---------------------------------------------------------------------------


def kacheln_aus_zip(pfad: Path, ebene: str, von_zoom: int, bis_zoom: int) -> Iterator[Kachel]:
    with zipfile.ZipFile(pfad) as zf:
        for info in zf.infolist():
            m = NAME.match(info.filename)
            if not m or m.group(1) != ebene:
                continue
            z, x, y = int(m.group(2)), int(m.group(3)), int(m.group(4))
            if von_zoom <= z <= bis_zoom:
                yield z, x, y, zf.read(info)


def kacheln_aus_ordner(ordner: Path, ebene: str, von_zoom: int, bis_zoom: int) -> Iterator[Kachel]:
    """Kacheln als `<z>/<x>/<y>.<ext>`, auch unter `<ordner>/kacheln/`."""
    ext = EBENEN[ebene]["ext"]
    for wurzel in (ordner, ordner / "kacheln"):
        if not wurzel.is_dir():
            continue
        for zdir in wurzel.iterdir():
            if not (zdir.is_dir() and zdir.name.isdigit()):
                continue
            z = int(zdir.name)
            if not (von_zoom <= z <= bis_zoom):
                continue
            for xdir in zdir.iterdir():
                if not (xdir.is_dir() and xdir.name.isdigit()):
                    continue
                for datei in xdir.glob(f"*.{ext}"):
                    if datei.stem.isdigit():
                        yield z, int(xdir.name), int(datei.stem), datei.read_bytes()


def zips_in(ordner: Path) -> list[Path]:
    return sorted({*ordner.glob("*.zip"), *(ordner / "bloecke").glob("*.zip")})


def manifest_pruefen(ordner: Path, ebene: str, protokoll=print) -> None:
    """Vergleicht einen vorhandenen v1-Manifest mit den ZIPs im Ordner (Namen und Grössen)."""
    name = "manifest.json" if ebene == "karte" else "wege.json"
    datei = ordner / name
    if not datei.exists():
        return
    manifest = json.loads(datei.read_text(encoding="utf-8"))
    fehlt = []
    for b in manifest.get("bloecke", {}).values():
        p = ordner / "bloecke" / b["datei"]
        if not p.exists():
            p = ordner / b["datei"]
        if not p.exists() or p.stat().st_size != b["groesse"]:
            fehlt.append(b["datei"])
    if fehlt:
        raise SystemExit(
            f"{name}: {len(fehlt)} Blöcke fehlen oder haben falsche Grösse: {fehlt[:5]}"
        )
    protokoll(f"{name}: alle {len(manifest.get('bloecke', {}))} Blöcke vorhanden")


def herunterladen(url: str, ziel: Path, sha256: str | None, groesse: int | None) -> None:
    """Lädt eine Datei, prüft SHA-256 und Grösse; bis zu viermal."""
    letzter: Exception | None = None
    for versuch in range(4):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "hikup-pmtiles"})
            h = hashlib.sha256()
            n = 0
            with urllib.request.urlopen(req, timeout=120) as r, open(ziel, "wb") as f:
                while True:
                    stueck = r.read(1 << 20)
                    if not stueck:
                        break
                    h.update(stueck)
                    n += len(stueck)
                    f.write(stueck)
            if groesse is not None and n != groesse:
                raise OSError(f"Grösse {n} statt {groesse}")
            if sha256 is not None and h.hexdigest() != sha256:
                raise OSError("SHA-256 stimmt nicht")
            return
        except (OSError, urllib.error.URLError) as e:
            letzter = e
            time.sleep(min(30, 2**versuch))
    raise RuntimeError(f"{url}: {letzter}")


def manifest_lesen(quelle: str) -> dict:
    if re.match(r"^https?://", quelle):
        with urllib.request.urlopen(
            urllib.request.Request(quelle, headers={"User-Agent": "hikup-pmtiles"}), timeout=60
        ) as r:
            return json.loads(r.read().decode("utf-8"))
    return json.loads(Path(quelle).read_text(encoding="utf-8"))


def kacheln_aus_manifest(
    manifest: dict,
    ebene: str,
    arbeit: Path,
    von_zoom: int,
    bis_zoom: int,
    laden: Callable[[str, Path, str | None, int | None], None] = herunterladen,
    protokoll=print,
) -> Iterator[Kachel]:
    """Lädt jeden Block einzeln, gibt seine Kacheln her und löscht den ZIP sofort."""
    basis = manifest["basis"].rstrip("/")
    bloecke = list(manifest["bloecke"].values())
    for i, b in enumerate(bloecke, 1):
        ziel = arbeit / f"block-{i}.zip"
        laden(f"{basis}/{b['release']}/{b['datei']}", ziel, b.get("sha256"), b.get("groesse"))
        try:
            yield from kacheln_aus_zip(ziel, ebene, von_zoom, bis_zoom)
        finally:
            ziel.unlink(missing_ok=True)
        if i % 100 == 0:
            protokoll(f"{i} / {len(bloecke)} Blöcke gelesen")


# ---------------------------------------------------------------------------
# Stufen 8-9 von swisstopo
# ---------------------------------------------------------------------------


def _kachel_nr(lon: float, lat: float, z: int) -> tuple[int, int]:
    import math

    n = 1 << z
    x = int((lon + 180.0) / 360.0 * n)
    lat_r = math.radians(lat)
    y = int((1.0 - math.asinh(math.tan(lat_r)) / math.pi) / 2.0 * n)
    return min(max(x, 0), n - 1), min(max(y, 0), n - 1)


def kachelliste_stufe8_9(
    grenze: tuple[float, float, float, float] = CH_GRENZE, zooms: Iterable[int] = (8, 9)
) -> list[tuple[int, int, int]]:
    """Alle (z, x, y) der Stufen 8-9, die die Schweiz berühren."""
    west, sued, ost, nord = grenze
    liste = []
    for z in zooms:
        x0, y0 = _kachel_nr(west, nord, z)
        x1, y1 = _kachel_nr(ost, sued, z)
        liste += [(z, x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1)]
    return liste


def _abrufen(url: str, kopf: dict[str, str]) -> bytes | None:
    for versuch in range(3):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=kopf), timeout=30) as r:
                return r.read()
        except urllib.error.HTTPError as e:
            if e.code in (400, 404):
                return None
            if versuch == 2:
                raise
        except urllib.error.URLError:
            if versuch == 2:
                raise
        time.sleep(2**versuch)
    return None


def als_webp(jpeg: bytes, qualitaet: int = 75) -> bytes:
    """Wie `bauen.als_webp`: WebP q75, Methode 4."""
    from PIL import Image

    with Image.open(io.BytesIO(jpeg)) as bild:
        aus = io.BytesIO()
        bild.convert("RGB").save(aus, "WEBP", quality=qualitaet, method=4)
        return aus.getvalue()


def png_leer(png: bytes) -> bool:
    from PIL import Image

    with Image.open(io.BytesIO(png)) as bild:
        return bild.convert("RGBA").getchannel("A").getextrema() == (0, 0)


def stufe8_9_holen(
    ordner: Path,
    ebene: str,
    *,
    abrufen: Callable[[str, dict[str, str]], bytes | None] = _abrufen,
    pause: float = 0.1,
    grenze: tuple[float, float, float, float] = CH_GRENZE,
    protokoll=print,
) -> int:
    """Holt die Kacheln der Stufen 8-9 von swisstopo nach `<ordner>/<z>/<x>/<y>.<ext>`.

    Höchstens 10 Anfragen je Sekunde (swisstopo erlaubt 15). Was schon im Ordner liegt, wird
    nicht neu geholt. Leere Wegkacheln werden nicht abgelegt. Gibt die Zahl neu geholter zurück.
    """
    info = EBENEN[ebene]
    neu = 0
    for z, x, y in kachelliste_stufe8_9(grenze):
        ziel = ordner / str(z) / str(x) / f"{y}.{info['ext']}"
        if ziel.exists():
            continue
        daten = abrufen(info["url"].format(z=z, x=x, y=y), KACHEL_KOPF)
        time.sleep(pause)
        if daten is None:
            continue
        if ebene == "karte":
            daten = als_webp(daten)
        elif png_leer(daten):
            continue
        ziel.parent.mkdir(parents=True, exist_ok=True)
        ziel.write_bytes(daten)
        neu += 1
    protokoll(f"Stufe 8-9: {neu} Kacheln von swisstopo geholt")
    return neu


# ---------------------------------------------------------------------------
# Zwischenspeicher: eine Datei je Stufe
# ---------------------------------------------------------------------------


class Zwischenspeicher:
    """Legt Kacheln je Stufe in eine Datei und merkt (tileId -> Lage). Doppelte tileIds fallen weg."""

    def __init__(self, ordner: Path):
        self.ordner = ordner
        ordner.mkdir(parents=True, exist_ok=True)
        self._f: dict[int, io.BufferedRandom] = {}
        self._ende: dict[int, int] = {}
        self.index: dict[int, dict[int, tuple[int, int]]] = {}

    def _datei(self, z: int):
        if z not in self._f:
            self._f[z] = open(self.ordner / f"stufe-{z}.bin", "w+b")
            self._ende[z] = 0
            self.index[z] = {}
        return self._f[z]

    def ablegen(self, z: int, x: int, y: int, daten: bytes) -> bool:
        if not daten:
            return False
        tid = zxy_to_tileid(z, x, y)
        f = self._datei(z)
        if tid in self.index[z]:
            return False
        f.seek(self._ende[z])
        f.write(daten)
        self.index[z][tid] = (self._ende[z], len(daten))
        self._ende[z] += len(daten)
        return True

    def stufen(self) -> list[int]:
        return sorted(self.index)

    def lesen(self, z: int, ort: tuple[int, int]) -> bytes:
        f = self._f[z]
        f.seek(ort[0])
        return f.read(ort[1])

    def verwerfen(self, z: int) -> None:
        f = self._f.pop(z, None)
        if f is not None:
            f.close()
        (self.ordner / f"stufe-{z}.bin").unlink(missing_ok=True)
        self.index.pop(z, None)

    def anzahl(self) -> int:
        return sum(len(i) for i in self.index.values())


# ---------------------------------------------------------------------------
# PMTiles schreiben
# ---------------------------------------------------------------------------


@contextmanager
def blattgroesse(n: int | None):
    """Erzwingt Blatt-Verzeichnisse mit höchstens `n` Einträgen (für kleine Prüfdateien)."""
    if n is None:
        yield
        return
    original = pm_writer.optimize_directories

    def eigen(entries, ziel_laenge):
        return pm_writer.build_roots_leaves(entries, n)

    pm_writer.optimize_directories = eigen
    try:
        yield
    finally:
        pm_writer.optimize_directories = original


def _gzip_fest(daten: bytes, **_kw) -> bytes:
    """gzip mit festen Huffman-Codes ohne Wiederholungen: Bytes hängen nur von den Daten ab.

    gzip.compress liefert je nach zlib (zlib-ng unter Windows, zlib unter Linux) andere Bytes;
    der eingecheckte Prüfvektor muss überall gleich ausfallen.
    """
    aus = bytearray([0x1F, 0x8B, 0x08, 0, 0, 0, 0, 0, 0, 0xFF])  # wie gzip.compress(mtime=0)
    puffer, bits = 0b011, 3  # letzter Block, feste Codes

    def schreibe(code: int, laenge: int) -> None:
        nonlocal puffer, bits
        for i in range(laenge - 1, -1, -1):  # Huffman-Codes gehen höchstes Bit zuerst
            puffer |= ((code >> i) & 1) << bits
            bits += 1
            if bits == 8:
                aus.append(puffer)
                puffer, bits = 0, 0

    for b in daten:
        if b < 144:
            schreibe(0x30 + b, 8)
        else:
            schreibe(0x190 + b - 144, 9)
    schreibe(0, 7)  # Ende des Blocks
    if bits:
        aus.append(puffer)
    aus += (zlib.crc32(daten) & 0xFFFFFFFF).to_bytes(4, "little")
    aus += (len(daten) & 0xFFFFFFFF).to_bytes(4, "little")
    return bytes(aus)


@contextmanager
def gzip_fest():
    """Lässt die pmtiles-Bibliothek Verzeichnisse mit `_gzip_fest` packen (für den Prüfvektor)."""
    fest = types.SimpleNamespace(compress=_gzip_fest, decompress=pm_tile.gzip.decompress)
    alt = pm_tile.gzip, pm_writer.gzip
    pm_tile.gzip = pm_writer.gzip = fest
    try:
        yield
    finally:
        pm_tile.gzip, pm_writer.gzip = alt


def _e7(grad: float) -> int:
    return int(round(grad * 10_000_000))


class Teildatei:
    def __init__(self, pfad: Path, ebene: str):
        self.pfad = pfad
        self.ebene = ebene
        self.f = open(pfad, "wb")
        self.w = Writer(self.f)
        self.erste: int | None = None
        self.letzte: int | None = None

    def schaetzung(self, extra: int) -> int:
        # Kacheldaten + Verzeichnisse (etwa 4-6 Byte je Eintrag) + Kopf, Metadaten, Root.
        return self.w.offset + extra + 8 * (len(self.w.tile_entries) + 1) + 512

    def leer(self) -> bool:
        return self.erste is None

    def ablegen(self, tid: int, daten: bytes) -> None:
        if self.erste is None:
            self.erste = tid
        self.letzte = tid
        self.w.write_tile(tid, daten)

    def abschliessen(self, stand: str) -> None:
        west, sued, ost, nord = CH_GRENZE
        kopf = {
            "version": 3,
            "tile_compression": Compression.NONE,
            "tile_type": EBENEN[self.ebene]["typ"],
            "min_lon_e7": _e7(west),
            "min_lat_e7": _e7(sued),
            "max_lon_e7": _e7(ost),
            "max_lat_e7": _e7(nord),
        }
        meta = {
            "name": f"Hikup {self.ebene}",
            "attribution": QUELLE,
            "type": "baselayer",
            "stand": stand,
        }
        self.w.finalize(kopf, meta)
        self.f.close()


def beschreiben(pfad: Path) -> dict:
    """Liest die fertige Datei: Grösse, SHA-256, Kopf (Header + Root) und Blatt-Hashes."""
    gesamt = hashlib.sha256()
    with open(pfad, "rb") as f:
        while True:
            s = f.read(1 << 22)
            if not s:
                break
            gesamt.update(s)
        f.seek(0)
        kopf_h = deserialize_header(f.read(127))
        root_ende = kopf_h["root_offset"] + kopf_h["root_length"]
        f.seek(0)
        kopf = f.read(root_ende)
        root = deserialize_directory(kopf[kopf_h["root_offset"] : root_ende])
        blaetter = {}
        for e in root:
            if e.run_length == 0:
                ab = kopf_h["leaf_directory_offset"] + e.offset
                f.seek(ab)
                blaetter[str(ab)] = hashlib.sha256(f.read(e.length)).hexdigest()
    return {
        "groesse": pfad.stat().st_size,
        "sha256": gesamt.hexdigest(),
        "kopfLaenge": root_ende,
        "kopfSha256": hashlib.sha256(kopf).hexdigest(),
        "blaetter": blaetter,
    }


def gh_hochlader(repo: str, tag: str, stand: str, ebene: str) -> Callable[[Path], None]:
    """Eine Funktion, die eine Datei per `gh release upload` ins Release legt.

    Das Release wird angelegt, wenn es fehlt. Token: GH_TOKEN oder GITHUB_TOKEN aus der Umgebung.
    """
    env = dict(os.environ)
    if "GH_TOKEN" not in env and "GITHUB_TOKEN" in env:
        env["GH_TOKEN"] = env["GITHUB_TOKEN"]

    def lauf(*a: str) -> subprocess.CompletedProcess:
        return subprocess.run(["gh", *a], capture_output=True, text=True, encoding="utf-8", env=env)

    def hoch(pfad: Path) -> None:
        if lauf("release", "view", tag, "--repo", repo).returncode != 0:
            r = lauf(
                "release", "create", tag, "--repo", repo, "--title", tag,
                "--notes", f"PMTiles {ebene}, Stand {stand}, {QUELLE}",
            )  # fmt: skip
            if r.returncode != 0 and lauf("release", "view", tag, "--repo", repo).returncode != 0:
                raise RuntimeError(f"Release {tag}: {r.stderr.strip()}")
        for _versuch in range(5):
            r = lauf("release", "upload", tag, str(pfad), "--repo", repo, "--clobber")
            if r.returncode == 0:
                return
            time.sleep(30 if "rate limit" not in r.stderr else 600)
        raise RuntimeError(f"Hochladen {pfad.name}: {r.stderr.strip()}")

    return hoch


def packen(
    kacheln: Iterable[Kachel],
    aus: Path,
    ebene: str,
    stand: str,
    *,
    arbeit: Path | None = None,
    grenze: int = GRENZE_BYTES,
    von_zoom: int = VON_ZOOM,
    bis_zoom: int = BIS_ZOOM,
    repo: str = REPO,
    release_tag: str | None = None,
    hochlader: Callable[[Path], None] | None = None,
    nach_hochladen_loeschen: bool = False,
    blatt: int | None = None,
    protokoll=print,
) -> dict:
    """Schreibt die Teildateien und das Manifest v2 nach `aus`; gibt das Manifest zurück."""
    if ebene not in EBENEN:
        raise ValueError(f"Ebene {ebene!r}")
    if grenze >= HARTE_GRENZE:
        raise ValueError("Grenze muss unter 2 GiB liegen")
    release_tag = release_tag or f"pm-{ebene}-{stand[:4]}-1"
    aus.mkdir(parents=True, exist_ok=True)
    eigene_arbeit = arbeit is None
    arbeit = Path(tempfile.mkdtemp(prefix="pmtiles-")) if arbeit is None else arbeit
    speicher = Zwischenspeicher(arbeit / "stufen")
    try:
        gelesen = 0
        for z, x, y, daten in kacheln:
            if von_zoom <= z <= bis_zoom:
                speicher.ablegen(z, x, y, daten)
            gelesen += 1
        if speicher.anzahl() == 0:
            raise SystemExit("Keine Kacheln gefunden")
        protokoll(f"{speicher.anzahl()} Kacheln im Zwischenspeicher ({gelesen} gelesen)")

        dateien: list[dict] = []
        teil: Teildatei | None = None

        def schliessen() -> None:
            nonlocal teil
            assert teil is not None
            teil.abschliessen(stand)
            eintrag = {"datei": teil.pfad.name, "release": release_tag}
            eintrag.update(beschreiben(teil.pfad))
            eintrag["_erste"], eintrag["_letzte"] = teil.erste, teil.letzte
            if eintrag["groesse"] >= HARTE_GRENZE:
                raise RuntimeError(f"{teil.pfad.name}: {eintrag['groesse']} Byte, über 2 GiB")
            dateien.append(eintrag)
            protokoll(f"{teil.pfad.name}: {eintrag['groesse'] / 1e6:.1f} MB")
            if hochlader is not None:
                hochlader(teil.pfad)
                if nach_hochladen_loeschen:
                    teil.pfad.unlink()
            teil = None

        with blattgroesse(blatt):
            for z in speicher.stufen():
                for tid, ort in sorted(speicher.index[z].items()):
                    daten = speicher.lesen(z, ort)
                    if (
                        teil is not None
                        and not teil.leer()
                        and teil.schaetzung(len(daten)) > grenze
                    ):
                        schliessen()
                    if teil is None:
                        teil = Teildatei(aus / f"{ebene}-{len(dateien) + 1:03d}.pmtiles", ebene)
                    teil.ablegen(tid, daten)
                speicher.verwerfen(z)
            if teil is not None:
                schliessen()
    finally:
        for z in list(speicher._f):
            speicher.verwerfen(z)
        if eigene_arbeit:
            shutil.rmtree(arbeit, ignore_errors=True)

    # Lückenlose Bereiche: Datei i deckt [vonId, bisId]; die nächste beginnt direkt danach.
    for i, d in enumerate(dateien):
        d["vonId"] = zxy_to_tileid(von_zoom, 0, 0) if i == 0 else dateien[i - 1]["bisId"] + 1
        d["bisId"] = (
            zxy_to_tileid(bis_zoom + 1, 0, 0) - 1 if i == len(dateien) - 1 else d["_letzte"]
        )
        del d["_erste"], d["_letzte"]
    schluessel = ["datei", "release", "groesse", "sha256", "vonId", "bisId",
                  "kopfLaenge", "kopfSha256", "blaetter"]  # fmt: skip
    manifest = {
        "version": 2,
        "stand": stand,
        "ebene": ebene,
        "vonZoom": von_zoom,
        "bisZoom": bis_zoom,
        "format": EBENEN[ebene]["ext"],
        "quelle": QUELLE,
        "leerWennFehlt": EBENEN[ebene]["leer_wenn_fehlt"],
        "spiegelAktiv": True,
        "basis": f"https://github.com/{repo}/releases/download",
        "dateien": [{k: d[k] for k in schluessel} for d in dateien],
    }
    name = f"{ebene}-pm.json"
    pfad = aus / name
    pfad.write_text(json.dumps(manifest, separators=(",", ":")), encoding="utf-8")
    protokoll(f"{name}: {len(dateien)} Dateien, {pfad.stat().st_size} Byte")
    if hochlader is not None:
        hochlader(pfad)
    return manifest


# ---------------------------------------------------------------------------
# Prüfvektor für den Dart-Leser
# ---------------------------------------------------------------------------

# (z, x, y) rund um Bern; 2x2 am Ende von z12 sind gleich und liegen in der Hilbert-Reihenfolge
# nebeneinander (Lauflänge > 1); die z11-Kachel (1067, 718) hat dieselben Bytes wie eine aus z9.
VEKTOR_KACHELN = [
    (8, 134, 89), (8, 135, 89), (9, 267, 178), (9, 268, 178), (9, 267, 179),
    (10, 534, 356), (10, 535, 356), (10, 534, 357), (10, 535, 357),
    (11, 1067, 718), (11, 1068, 718), (11, 1067, 719),
    (12, 2134, 1436), (12, 2135, 1436), (12, 2134, 1437), (12, 2135, 1437),
    (12, 2136, 1436), (12, 2137, 1436), (12, 2136, 1437), (12, 2137, 1437),
    (12, 2138, 1436), (12, 2139, 1437),
]  # fmt: skip
VEKTOR_FEHLEND = [(8, 136, 89), (12, 2140, 1436), (12, 2100, 1400), (9, 266, 178)]
VEKTOR_BLATT = 6


def _vektor_daten(z: int, x: int, y: int) -> bytes:
    if (z, x, y) in {(12, 2134, 1436), (12, 2135, 1436), (12, 2134, 1437), (12, 2135, 1437)}:
        z, x, y = 12, 0, 0  # gleiche Bytes
    if (z, x, y) == (11, 1067, 718):
        z, x, y = 9, 267, 178  # gleiche Bytes wie eine entfernte Kachel
    s = hashlib.sha256(f"hikup-pmtiles-{z}/{x}/{y}".encode()).digest()
    return s * (1 + (z * 7 + x + y) % 5)


def pruefvektor_erzeugen(pmtiles_pfad: Path, json_pfad: Path | None = None) -> dict:
    """Schreibt eine kleine PMTiles-Datei mit Blatt-Verzeichnissen und die Beschreibung dazu."""
    pmtiles_pfad.parent.mkdir(parents=True, exist_ok=True)
    kacheln = sorted(((zxy_to_tileid(*k), k) for k in VEKTOR_KACHELN), key=lambda t: t[0])
    with blattgroesse(VEKTOR_BLATT), gzip_fest():
        teil = Teildatei(pmtiles_pfad, "karte")
        for tid, (z, x, y) in kacheln:
            teil.ablegen(tid, _vektor_daten(z, x, y))
        teil.abschliessen("2026-01-01")
    b = beschreiben(pmtiles_pfad)
    with open(pmtiles_pfad, "rb") as f:
        h = deserialize_header(f.read(127))
    beschr = {
        "datei": pmtiles_pfad.name,
        "groesse": b["groesse"],
        "sha256": b["sha256"],
        "kopfLaenge": b["kopfLaenge"],
        "kopfSha256": b["kopfSha256"],
        "blaetter": b["blaetter"],
        "header": {
            "rootOffset": h["root_offset"],
            "rootLength": h["root_length"],
            "metadataOffset": h["metadata_offset"],
            "metadataLength": h["metadata_length"],
            "leafOffset": h["leaf_directory_offset"],
            "leafLength": h["leaf_directory_length"],
            "tileDataOffset": h["tile_data_offset"],
            "tileDataLength": h["tile_data_length"],
            "addressedTiles": h["addressed_tiles_count"],
            "tileEntries": h["tile_entries_count"],
            "tileContents": h["tile_contents_count"],
            "clustered": h["clustered"],
            "internalCompression": h["internal_compression"].name,
            "tileCompression": h["tile_compression"].name,
            "tileType": h["tile_type"].name,
            "minZoom": h["min_zoom"],
            "maxZoom": h["max_zoom"],
        },
        "kacheln": [
            {
                "z": z,
                "x": x,
                "y": y,
                "tileId": tid,
                "laenge": len(_vektor_daten(z, x, y)),
                "sha256": hashlib.sha256(_vektor_daten(z, x, y)).hexdigest(),
            }
            for tid, (z, x, y) in kacheln
        ],  # fmt: skip
        "fehlend": [
            {"z": z, "x": x, "y": y, "tileId": zxy_to_tileid(z, x, y)} for z, x, y in VEKTOR_FEHLEND
        ],
    }
    if json_pfad is not None:
        json_pfad.write_text(json.dumps(beschr, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    return beschr


# ---------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    a = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    a.add_argument("--ebene", choices=sorted(EBENEN))
    a.add_argument("--stand", help="Datum der Kachelkopie, JJJJ-MM-TT")
    a.add_argument(
        "--quelle", type=Path, action="append", default=[], help="Ordner mit ZIPs/Kacheln"
    )
    a.add_argument("--manifest", help="Manifest v1 (Pfad oder URL): Blöcke einzeln herunterladen")
    a.add_argument("--aus", type=Path, default=Path("pmtiles-aus"))
    a.add_argument("--arbeit", type=Path, help="Ordner für die Zwischendateien")
    a.add_argument("--grenze", type=int, default=GRENZE_BYTES)
    a.add_argument("--von-zoom", type=int, default=VON_ZOOM)
    a.add_argument("--bis-zoom", type=int, default=BIS_ZOOM)
    a.add_argument("--stufe8-9-ordner", type=Path, help="Kacheln der Stufen 8-9 <z>/<x>/<y>.<ext>")
    a.add_argument(
        "--stufe8-9-holen", action="store_true", help="fehlende Stufen 8-9 von swisstopo"
    )
    a.add_argument("--repo", default=REPO)
    a.add_argument("--release-tag")
    a.add_argument("--hochladen", action="store_true", help="Dateien sofort ins Release laden")
    a.add_argument("--behalten", action="store_true", help="hochgeladene Dateien nicht löschen")
    a.add_argument("--pruefvektor", type=Path, help="nur den Prüfvektor schreiben (Pfad .pmtiles)")
    args = a.parse_args(argv)

    if args.pruefvektor:
        pruefvektor_erzeugen(args.pruefvektor, args.pruefvektor.with_suffix(".json"))
        return 0
    if not (args.ebene and args.stand) or not (args.quelle or args.manifest):
        a.error("--ebene, --stand und --quelle oder --manifest sind nötig")

    arbeit = args.arbeit or Path(tempfile.mkdtemp(prefix="pmtiles-"))
    arbeit.mkdir(parents=True, exist_ok=True)

    def alle() -> Iterator[Kachel]:
        if args.stufe8_9_ordner:
            if args.stufe8_9_holen:
                stufe8_9_holen(args.stufe8_9_ordner, args.ebene)
            yield from kacheln_aus_ordner(
                args.stufe8_9_ordner, args.ebene, args.von_zoom, args.bis_zoom
            )
        for ordner in args.quelle:
            manifest_pruefen(ordner, args.ebene)
            for zp in zips_in(ordner):
                yield from kacheln_aus_zip(zp, args.ebene, args.von_zoom, args.bis_zoom)
            yield from kacheln_aus_ordner(ordner, args.ebene, args.von_zoom, args.bis_zoom)
        if args.manifest:
            yield from kacheln_aus_manifest(
                manifest_lesen(args.manifest), args.ebene, arbeit, args.von_zoom, args.bis_zoom
            )

    if args.stufe8_9_holen and not args.stufe8_9_ordner:
        args.stufe8_9_ordner = arbeit / "stufe8-9"
    hoch = (
        gh_hochlader(args.repo, args.release_tag or f"pm-{args.ebene}-{args.stand[:4]}-1",
                     args.stand, args.ebene)
        if args.hochladen
        else None
    )  # fmt: skip
    packen(
        alle(), args.aus, args.ebene, args.stand,
        arbeit=arbeit, grenze=args.grenze, von_zoom=args.von_zoom, bis_zoom=args.bis_zoom,
        repo=args.repo, release_tag=args.release_tag, hochlader=hoch,
        nach_hochladen_loeschen=args.hochladen and not args.behalten,
    )  # fmt: skip
    return 0


if __name__ == "__main__":
    sys.exit(main())
