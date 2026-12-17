"""
Etiquetadora de Música
Autor: Rosbel Valdespino Bandomo
Herramienta en español para etiquetar audio, normalizar volumen (LUFS)
y detectar archivos de audio duplicados.
"""

import asyncio
from contextlib import contextmanager
import csv
import hashlib
import json
import logging
import os
import re
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
import aiohttp
from dotenv import load_dotenv
from lyricsgenius import Genius
from mutagen import File as MutagenFile
from mutagen.easyid3 import EasyID3
from mutagen.flac import FLAC, Picture
from mutagen.id3 import APIC, COMM, ID3
from mutagen.mp4 import MP4, MP4Cover
import musicbrainzngs
import requests

if os.name == "nt":
    import msvcrt
else:
    import select
    import termios
    import tty

try:
    import synced_lyrics
except ImportError:
    synced_lyrics = None

try:
    import syncedlyrics as sl_multi
except ImportError:
    sl_multi = None

# ==================== CONFIGURACIÓN ====================
load_dotenv()
GENIUS_TOKEN = os.getenv("GENIUS_TOKEN", "TU_TOKEN_DE_GENIUS").strip()
ACOUSTID_API_KEY = os.getenv("ACOUSTID_API_KEY", "TU_API_KEY_DE_ACOUSTID").strip()
AUDD_API_TOKEN = os.getenv("AUDD_API_TOKEN", "TU_TOKEN_DE_AUDD").strip()

AUDIO_LRC_URLS = {
    "1": ("SubtitleKit (audio -> .srt / .lrc)", "https://subtitlekit.com/en/audio-to-srt/"),
    "2": ("Transcri.io (audio -> .srt)", "https://transcri.io/en/audio-to-text/mp3-to-srt"),
    "3": ("Audo (audio -> .srt)", "https://audo.ai/srt-file-generator"),
}
AHA_UPLOAD_URL = "https://aha-music.com/es/upload"

IS_TERMUX = os.path.exists("/data/data/com.termux")

musicbrainzngs.set_useragent("MusicTagger", "1.0", "tu_correo@ejemplo.com")
EXTENSIONES_SOPORTADAS = (".mp3", ".flac", ".m4a", ".wav", ".ogg", ".opus", ".aac", ".wma")
EXTENSIONES_ETIQUETADO = (".mp3", ".flac", ".m4a", ".wav")

TIMEOUT_HTTP = 120
TIMEOUT_AUDD = 240
TIMEOUT_LETRAS = 120
REINTENTOS = 4
ESPERA_REINTENTO = 3

GENIUS_DESACTIVADO = False
SIN_INTERNET_CACHE = None
SIN_INTERNET_TS = 0.0
CONTINUAR_SIN_INTERNET_GLOBAL = None
SOLICITAR_INTERRUPCION = False
VOLVER_MENU_PRINCIPAL = False
ESTADO_NORMALIZACION_ACTIVO = None
# =======================================================


def es_ruta_en_normalized(ruta):
    """Devuelve True si la ruta apunta o está dentro de una carpeta 'normalized'."""
    if not ruta:
        return False
    norm_abs = os.path.abspath(ruta).replace("\\", "/")
    partes = [p.lower() for p in norm_abs.split("/") if p]
    return "normalized" in partes


def recolectar_audios_carpeta(ruta_carpeta, extensiones=EXTENSIONES_ETIQUETADO):
    """Lista archivos de audio en una carpeta desestimando siempre 'normalized'."""
    if not ruta_carpeta or not os.path.isdir(ruta_carpeta) or es_ruta_en_normalized(ruta_carpeta):
        return []
    encontrados = []
    for dirpath, dirnames, filenames in os.walk(ruta_carpeta):
        dirnames[:] = [d for d in dirnames if d.lower() != "normalized"]
        if es_ruta_en_normalized(dirpath):
            continue
        for fn in sorted(filenames):
            if fn.lower().endswith(extensiones):
                full = os.path.abspath(os.path.join(dirpath, fn))
                if not es_ruta_en_normalized(full) and os.path.isfile(full):
                    encontrados.append(full)
    return sorted(encontrados)


def _resolver_ruta_reporte(carpeta_base, nombre_archivo):
    if IS_TERMUX and os.path.isdir(os.path.expanduser("~/storage/downloads")):
        return os.path.expanduser(f"~/storage/downloads/{nombre_archivo}")
    if carpeta_base and os.path.isdir(carpeta_base) and not es_ruta_en_normalized(carpeta_base):
        return os.path.join(carpeta_base, nombre_archivo)
    return os.path.abspath(nombre_archivo)


def aviso_corto(icono, etiqueta, detalle="", sangria="   "):
    """Imprime un aviso breve y llamativo sin detalles técnicos largos."""
    limpio_etiqueta = (etiqueta or "").strip().upper()
    limpio_detalle = (detalle or "").strip()
    if limpio_detalle:
        print(f"{sangria}{icono} {limpio_etiqueta} · {limpio_detalle}")
    else:
        print(f"{sangria}{icono} {limpio_etiqueta}")


def reiniciar_interrupcion():
    global SOLICITAR_INTERRUPCION, VOLVER_MENU_PRINCIPAL
    SOLICITAR_INTERRUPCION = False
    VOLVER_MENU_PRINCIPAL = False


def activar_interrupcion_por_tecla():
    global SOLICITAR_INTERRUPCION, VOLVER_MENU_PRINCIPAL
    VOLVER_MENU_PRINCIPAL = True
    if not SOLICITAR_INTERRUPCION:
        SOLICITAR_INTERRUPCION = True
        sys.stdout.write("\n⏳ ESPERA · volviendo al menú...\n")
        sys.stdout.flush()


def preguntar_reintentar_o_menu(contexto="fallo", sangria="   "):
    """Pregunta siempre si se desea reintentar [R] o volver al menú principal [M]."""
    global VOLVER_MENU_PRINCIPAL
    aviso_corto("⚠️", "FALLO", contexto, sangria=sangria)
    while True:
        dec = input(f"{sangria}[R] Reintentar · [M] Volver al menú principal: ").strip().lower()
        if dec in ("r", "reintentar"):
            return "r"
        if dec in ("m", "menu", "menú", "x", "s"):
            VOLVER_MENU_PRINCIPAL = True
            return "m"
        aviso_corto("❗", "OPCIÓN INVÁLIDA", "usa R o M", sangria=sangria)


class EscuchaTeclaX:
    """Escucha si el usuario pulsa 'x' o 'X' mientras corre un proceso largo."""

    def __init__(self):
        self._detener = threading.Event()
        self._hilo = None
        self._fd = None
        self._attrs_originales = None

    def __enter__(self):
        self._detener.clear()
        if os.name == "nt":
            self._hilo = threading.Thread(target=self._vigilar_windows, daemon=True)
            self._hilo.start()
        else:
            try:
                if sys.stdin.isatty():
                    self._fd = sys.stdin.fileno()
                    self._attrs_originales = termios.tcgetattr(self._fd)
                    tty.setcbreak(self._fd)
                    self._hilo = threading.Thread(target=self._vigilar_posix, daemon=True)
                    self._hilo.start()
            except Exception:
                self._fd = None
                self._attrs_originales = None
        return self

    def _vigilar_windows(self):
        while not self._detener.is_set():
            try:
                if msvcrt.kbhit():
                    ch = msvcrt.getwch()
                    if ch and ch.lower() == "x":
                        activar_interrupcion_por_tecla()
                        break
            except Exception:
                break
            time.sleep(0.05)

    def _vigilar_posix(self):
        while not self._detener.is_set() and self._fd is not None:
            try:
                listos, _, _ = select.select([self._fd], [], [], 0.08)
                if listos:
                    ch = os.read(self._fd, 1).decode("utf-8", errors="ignore")
                    if ch.lower() == "x":
                        activar_interrupcion_por_tecla()
                        break
            except Exception:
                break

    def __exit__(self, exc_type, exc_val, exc_tb):
        self._detener.set()
        if self._hilo and self._hilo.is_alive():
            self._hilo.join(timeout=0.2)
        if self._fd is not None and self._attrs_originales is not None:
            try:
                termios.tcsetattr(self._fd, termios.TCSADRAIN, self._attrs_originales)
            except Exception:
                pass


def comprobar_internet(forzar=False):
    global SIN_INTERNET_CACHE, SIN_INTERNET_TS
    ahora = time.monotonic()
    if not forzar and SIN_INTERNET_CACHE is not None and (ahora - SIN_INTERNET_TS) < 8:
        return not SIN_INTERNET_CACHE

    conectado = False
    for host, puerto in (("1.1.1.1", 53), ("8.8.8.8", 53), ("itunes.apple.com", 443)):
        try:
            with socket.create_connection((host, puerto), timeout=4):
                conectado = True
                break
        except OSError:
            continue

    SIN_INTERNET_CACHE = not conectado
    SIN_INTERNET_TS = ahora
    return conectado


def preguntar_continuar_sin_internet(motivo="sin conexión", recordar=False):
    global CONTINUAR_SIN_INTERNET_GLOBAL, VOLVER_MENU_PRINCIPAL
    aviso_corto("🚫", "SIN INTERNET", motivo)
    if recordar and CONTINUAR_SIN_INTERNET_GLOBAL is not None:
        return CONTINUAR_SIN_INTERNET_GLOBAL

    while True:
        resp = input("   ¿Reintentar red [R], seguir offline [S] o volver al menú [M]? [S]: ").strip().lower()
        if resp in ("", "s", "si", "sí", "y"):
            if recordar:
                CONTINUAR_SIN_INTERNET_GLOBAL = True
            aviso_corto("📂", "MODO OFFLINE", "activo")
            return True
        if resp in ("r", "reintentar"):
            if comprobar_internet(forzar=True):
                if recordar:
                    CONTINUAR_SIN_INTERNET_GLOBAL = False
                aviso_corto("🌐", "CONEXIÓN ACTIVA", "reintentando")
                return False
            aviso_corto("🚫", "SIN INTERNET", "aún sin red")
        elif resp in ("m", "menu", "menú", "n", "no"):
            VOLVER_MENU_PRINCIPAL = True
            if recordar:
                CONTINUAR_SIN_INTERNET_GLOBAL = False
            return False
        else:
            aviso_corto("❗", "OPCIÓN INVÁLIDA", "usa R, S o M")


def _es_error_red_o_timeout(exc):
    texto = f"{type(exc).__name__} {exc}".lower()
    claves = (
        "timeout",
        "timed out",
        "connection",
        "max retries exceeded",
        "network is unreachable",
        "name or service not known",
        "temporary failure in name resolution",
        "ssl",
        "eof",
        "reset by peer",
        "broken pipe",
        "not valid json",
        "jsondecodeerror",
        "expecting value",
    )
    return any(k in texto for k in claves)


def _alerta_red(detalle="reintentando"):
    if not comprobar_internet():
        aviso_corto("🚫", "SIN INTERNET", "modo offline")
    else:
        aviso_corto("⚡", "RED INESTABLE", detalle)


@contextmanager
def silenciar_logs_red():
    loggers_objetivo = [
        logging.getLogger("urllib3"),
        logging.getLogger("requests"),
        logging.getLogger("aiohttp"),
        logging.getLogger("asyncio"),
        logging.getLogger("syncedlyrics"),
    ]
    niveles_previos = [lg.level for lg in loggers_objetivo]
    for lg in loggers_objetivo:
        lg.setLevel(logging.CRITICAL)

    class _FiltroRedStderr:
        def __init__(self, stream_real):
            self._real = stream_real

        def write(self, data):
            if not data:
                return 0
            bajo = data.lower()
            if any(
                marca in bajo
                for marca in (
                    "httpsconnectionpool",
                    "httpconnectionpool",
                    "connecttimeouterror",
                    "read timed out",
                    "max retries exceeded",
                    "network is unreachable",
                    "an error occurred while searching for an lrc",
                    "response is not valid json",
                    "traceback",
                    "clientconnectorerror",
                )
            ):
                return len(data)
            return self._real.write(data)

        def flush(self):
            self._real.flush()

    stderr_previo = sys.stderr
    sys.stderr = _FiltroRedStderr(stderr_previo)
    try:
        yield
    finally:
        sys.stderr = stderr_previo
        for lg, nivel in zip(loggers_objetivo, niveles_previos):
            lg.setLevel(nivel)


def limpiar_pantalla():
    os.system("cls" if os.name == "nt" else "clear")


def _formatear_barra(porcentaje):
    pct = max(0, min(100, int(round(porcentaje))))
    llenos = pct // 5
    return "#" * llenos + "-" * (20 - llenos), pct


def _imprimir_barra_proceso(etiqueta_paso, pct_paso, pct_cola):
    b_paso, p_paso = _formatear_barra(pct_paso)
    b_cola, p_cola = _formatear_barra(pct_cola)
    print(f"   {etiqueta_paso:<10} [{b_paso}] {p_paso:3d}%")
    print(f"   {'Cola':<10} [{b_cola}] {p_cola:3d}%")


def limpiar_nombre(texto):
    return re.sub(r'[\\/*?:"<>|]', "", texto or "").strip()


def normalizar_url_portada(url):
    if not url:
        return ""
    return re.sub(r"(\{w\}x\{h\}|%7Bw%7Dx%7Bh%7D)", "500x500", url.strip())


def leer_metadatos_internos(filepath):
    if es_ruta_en_normalized(filepath):
        return None
    try:
        audio = MutagenFile(filepath, easy=True)
        if not audio or not audio.tags:
            return None
        tags = audio.tags

        def _primero(clave):
            val = tags.get(clave)
            if isinstance(val, list) and val:
                return str(val[0]).strip()
            if isinstance(val, str):
                return val.strip()
            return ""

        titulo = _primero("title")
        artista = _primero("artist")
        album = _primero("album")
        anio = _primero("date") or _primero("year")
        procedencia = _primero("comment")
        if anio:
            anio = anio[:4]

        if titulo or artista:
            return {
                "title": titulo or os.path.splitext(os.path.basename(filepath))[0],
                "artist": artista or "Artista Desconocido",
                "album": album,
                "year": anio,
                "procedencia": procedencia,
                "coverart": "",
                "fuente": "Tags Locales",
            }
    except Exception:
        pass
    return None


def cargar_catalogo_offline(carpeta_base):
    registros = []
    if es_ruta_en_normalized(carpeta_base):
        return registros
    json_path = os.path.join(carpeta_base, "metadata_offline.json")
    csv_path = os.path.join(carpeta_base, "metadata_offline.csv")

    if os.path.isfile(json_path):
        try:
            with open(json_path, "r", encoding="utf-8") as f:
                data = json.load(f)
            if isinstance(data, list):
                for item in data:
                    if isinstance(item, dict) and item.get("title") and item.get("artist"):
                        proc = (
                            item.get("procedencia")
                            or item.get("origen")
                            or item.get("source")
                            or ""
                        )
                        registros.append({
                            "archivo": str(item.get("archivo", "")).strip(),
                            "title": str(item.get("title", "")).strip(),
                            "artist": str(item.get("artist", "")).strip(),
                            "album": str(item.get("album", "")).strip(),
                            "year": str(item.get("year", "")).strip()[:4],
                            "procedencia": str(proc).strip(),
                            "coverart": "",
                            "fuente": "Catálogo Offline",
                        })
        except Exception:
            aviso_corto("⚠️", "CATÁLOGO JSON", "formato inválido")

    if os.path.isfile(csv_path):
        try:
            with open(csv_path, "r", encoding="utf-8", errors="ignore") as f:
                lector = csv.DictReader(f)
                for fila in lector:
                    tit = (fila.get("title") or fila.get("titulo") or "").strip()
                    art = (fila.get("artist") or fila.get("artista") or "").strip()
                    proc = (
                        fila.get("procedencia")
                        or fila.get("origen")
                        or fila.get("source")
                        or ""
                    ).strip()
                    if tit and art:
                        registros.append({
                            "archivo": (fila.get("archivo") or fila.get("file") or "").strip(),
                            "title": tit,
                            "artist": art,
                            "album": (fila.get("album") or "").strip(),
                            "year": (fila.get("year") or fila.get("anio") or "").strip()[:4],
                            "procedencia": proc,
                            "coverart": "",
                            "fuente": "Catálogo Offline",
                        })
        except Exception:
            aviso_corto("⚠️", "CATÁLOGO CSV", "formato inválido")

    return registros


def buscar_en_catalogo_offline(catalogo, nombre_archivo, consulta=""):
    if not catalogo:
        return []
    base_nombre = os.path.splitext(nombre_archivo)[0].lower()
    q = (consulta or base_nombre).strip().lower()
    coincidencias = []

    for reg in catalogo:
        arch_reg = reg.get("archivo", "").lower()
        tit_reg = reg.get("title", "").lower()
        art_reg = reg.get("artist", "").lower()
        combo = f"{art_reg} - {tit_reg} {art_reg} {tit_reg}"

        if arch_reg and (arch_reg == nombre_archivo.lower() or os.path.splitext(arch_reg)[0] == base_nombre):
            coincidencias.append(reg)
        elif q and (q in combo or all(pal in combo for pal in q.split() if len(pal) > 1)):
            coincidencias.append(reg)

    return coincidencias[:8]


def preparar_metadata_con_procedencia(eleccion, pedir_si_falta=True):
    meta = dict(eleccion)
    proc = (meta.get("procedencia") or "").strip()
    if pedir_si_falta:
        if proc:
            nuevo_proc = input(f"   Procedencia [{proc}] (Enter = igual): ").strip()
            if nuevo_proc:
                proc = nuevo_proc
        else:
            proc = input("   Procedencia (Enter = omitir): ").strip()
    meta["procedencia"] = proc
    return meta


def adivinar_desde_archivo(filepath):
    nombre = os.path.splitext(os.path.basename(filepath))[0]
    if " - " in nombre or " – " in nombre:
        partes = re.split(r" - | – ", nombre, maxsplit=1)
        if len(partes) == 2 and partes[0].strip() and partes[1].strip():
            return partes[0].strip(), partes[1].strip()
    return None, None


def extraer_fragmento(filepath, segundos=30):
    if not shutil.which("ffmpeg"):
        return filepath, False

    tmp = tempfile.NamedTemporaryFile(suffix=".mp3", delete=False)
    tmp_path = tmp.name
    tmp.close()

    try:
        subprocess.run(
            [
                "ffmpeg", "-y", "-i", filepath,
                "-t", str(segundos),
                "-vn", "-ac", "1", "-ar", "22050", "-b:a", "64k",
                tmp_path,
            ],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=True,
        )
        if os.path.exists(tmp_path) and os.path.getsize(tmp_path) > 0:
            return tmp_path, True
    except Exception:
        pass

    if os.path.exists(tmp_path):
        try:
            os.remove(tmp_path)
        except OSError:
            pass
    return filepath, False


def limpiar_temporal(path, es_temporal):
    if es_temporal and path and os.path.exists(path):
        try:
            os.remove(path)
        except OSError:
            pass


def escanear_multimedia_android(ruta):
    if IS_TERMUX and shutil.which("termux-media-scan"):
        try:
            subprocess.run(["termux-media-scan", ruta], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False)
        except Exception:
            pass


def abrir_en_navegador(url):
    if not comprobar_internet(forzar=True):
        preguntar_continuar_sin_internet("sin conexión para abrir enlace")
        return
    if IS_TERMUX and shutil.which("termux-open-url"):
        try:
            subprocess.run(["termux-open-url", url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False)
            return
        except Exception:
            aviso_corto("⚠️", "NAVEGADOR", "no se pudo abrir")


def srt_a_lrc(contenido_srt, title="", artist=""):
    lineas_lrc = []
    if title:
        lineas_lrc.append(f"[ti:{title}]")
    if artist:
        lineas_lrc.append(f"[ar:{artist}]")
    if lineas_lrc:
        lineas_lrc.append("")

    bloques = re.split(r"\r?\n\s*\r?\n", contenido_srt.strip())
    patron_tiempo = re.compile(
        r"(\d{1,2}):(\d{2}):(\d{2})[,.](\d{1,3})\s*-->"
    )

    for bloque in bloques:
        lineas = [l.strip() for l in bloque.splitlines() if l.strip()]
        if not lineas:
            continue
        tiempo_match = None
        idx_texto = 0
        for idx, l in enumerate(lineas):
            m = patron_tiempo.search(l)
            if m:
                tiempo_match = m
                idx_texto = idx + 1
                break
        if not tiempo_match or idx_texto >= len(lineas):
            continue

        horas = int(tiempo_match.group(1))
        mins = int(tiempo_match.group(2)) + horas * 60
        segs = int(tiempo_match.group(3))
        ms_str = tiempo_match.group(4).ljust(3, "0")[:3]
        centesimas = int(ms_str) // 10

        texto_sub = " ".join(lineas[idx_texto:]).strip()
        if texto_sub:
            lineas_lrc.append(f"[{mins:02d}:{segs:02d}.{centesimas:02d}]{texto_sub}")

    return "\n".join(lineas_lrc).strip()


def guardar_lrc_archivo(filepath, title, artist, contenido_lrc):
    lrc_path = os.path.splitext(filepath)[0] + ".lrc"
    texto = contenido_lrc.strip()
    if "-->" in texto:
        texto = srt_a_lrc(texto, title=title, artist=artist)
    elif not texto.startswith("[ti:"):
        texto = f"[ti:{title}]\n[ar:{artist}]\n\n{texto}"
    with open(lrc_path, "w", encoding="utf-8") as f:
        f.write(texto + "\n")
    return lrc_path


def buscar_lrc_fallback_lrclib(artist, title):
    if not comprobar_internet():
        return None
    query = requests.utils.quote(f"{artist} {title}".strip())
    url = f"https://lrclib.net/api/search?q={query}"
    with silenciar_logs_red():
        for intento in range(REINTENTOS):
            if not comprobar_internet():
                return None
            try:
                resp = requests.get(
                    url,
                    headers={"User-Agent": "MusicTagger/1.0"},
                    timeout=TIMEOUT_HTTP,
                )
                resp.raise_for_status()
                items = resp.json()
                if isinstance(items, list):
                    for item in items:
                        synced = item.get("syncedLyrics")
                        if synced and synced.strip():
                            return synced.strip()
                return None
            except Exception as e:
                if _es_error_red_o_timeout(e):
                    _alerta_red(f"letras {intento + 1}/{REINTENTOS}")
                if intento < REINTENTOS - 1:
                    time.sleep(ESPERA_REINTENTO)
    return None


def buscar_en_itunes(query_texto, limite=5):
    if not comprobar_internet():
        preguntar_continuar_sin_internet("sin conexión para iTunes")
        return []
    url = (
        f"https://itunes.apple.com/search"
        f"?term={requests.utils.quote(query_texto)}&entity=song&limit={limite}"
    )
    with silenciar_logs_red():
        for intento in range(REINTENTOS):
            if not comprobar_internet():
                preguntar_continuar_sin_internet("conexión perdida en iTunes")
                return []
            try:
                response = requests.get(url, timeout=TIMEOUT_HTTP)
                response.raise_for_status()
                data = response.json()
                resultados = []
                for item in data.get("results", []):
                    cover = normalizar_url_portada(
                        item.get("artworkUrl100", "").replace("100x100bb", "500x500bb")
                    )
                    resultados.append({
                        "title": item.get("trackName", "Desconocido"),
                        "artist": item.get("artistName", "Desconocido"),
                        "album": item.get("collectionName", ""),
                        "year": item.get("releaseDate", "")[:4] if item.get("releaseDate") else "",
                        "coverart": cover,
                        "fuente": "iTunes",
                    })
                return resultados
            except Exception as e:
                if _es_error_red_o_timeout(e):
                    _alerta_red(f"iTunes {intento + 1}/{REINTENTOS}")
                if intento < REINTENTOS - 1:
                    time.sleep(ESPERA_REINTENTO)
    return []


def get_cover_from_itunes(artist, title):
    if not comprobar_internet():
        return None
    res = buscar_en_itunes(f"{artist} {title}", limite=1)
    if res:
        return normalizar_url_portada(res[0].get("coverart", ""))
    return None


def descargar_imagen_portada(url):
    url_limpia = normalizar_url_portada(url)
    if not url_limpia or not comprobar_internet():
        return None
    with silenciar_logs_red():
        for intento in range(REINTENTOS):
            if not comprobar_internet():
                return None
            try:
                resp = requests.get(url_limpia, timeout=TIMEOUT_HTTP)
                resp.raise_for_status()
                if not resp.content:
                    raise ValueError("portada vacía")
                return resp.content
            except Exception as e:
                if intento < REINTENTOS - 1:
                    if _es_error_red_o_timeout(e):
                        _alerta_red(f"portada {intento + 1}/{REINTENTOS}")
                    time.sleep(ESPERA_REINTENTO)
                else:
                    raise


def get_all_options(filepath, catalogo_offline=None):
    opciones = []

    tags_locales = leer_metadatos_internos(filepath)
    if tags_locales:
        opciones.append(tags_locales)

    if catalogo_offline:
        opciones.extend(buscar_en_catalogo_offline(catalogo_offline, os.path.basename(filepath)))

    artista, titulo = adivinar_desde_archivo(filepath)
    if artista and titulo:
        opciones.append({
            "title": titulo,
            "artist": artista,
            "album": "",
            "year": "",
            "coverart": "",
            "fuente": "Nombre Archivo",
        })

    if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
        return opciones[:5]

    hay_red = comprobar_internet(forzar=True)
    if not hay_red:
        preguntar_continuar_sin_internet("sin red para buscar online", recordar=True)
    else:
        if ACOUSTID_API_KEY and "TU_API_KEY" not in ACOUSTID_API_KEY and not SOLICITAR_INTERRUPCION:
            with silenciar_logs_red():
                try:
                    import acoustid
                    results = acoustid.match(ACOUSTID_API_KEY, filepath)
                    for score, recording_id, title, artist in results:
                        if score > 0.4 and title and artist:
                            album, year = "", ""
                            try:
                                res = musicbrainzngs.get_recording_by_id(
                                    recording_id, includes=["artists", "releases"]
                                )
                                rec = res.get("recording", {})
                                if "release-list" in rec and rec["release-list"]:
                                    rel = rec["release-list"][0]
                                    album = rel.get("title", "")
                                    year = rel.get("date", "")[:4] if rel.get("date") else ""
                            except Exception:
                                pass
                            opciones.append({
                                "title": title,
                                "artist": artist,
                                "album": album,
                                "year": year,
                                "coverart": f"https://coverartarchive.org/release/{recording_id}/front-500",
                                "fuente": "AcoustID",
                            })
                except Exception as e:
                    if _es_error_red_o_timeout(e):
                        preguntar_continuar_sin_internet("fallo al identificar audio", recordar=True)
                    else:
                        aviso_corto("🔎", "SIN COINCIDENCIA", "huella de audio no hallada")

        if (
            not SOLICITAR_INTERRUPCION
            and not VOLVER_MENU_PRINCIPAL
            and not CONTINUAR_SIN_INTERNET_GLOBAL
            and AUDD_API_TOKEN
            and "TU_TOKEN" not in AUDD_API_TOKEN
            and comprobar_internet()
        ):
            frag_path, es_temp = extraer_fragmento(filepath, 30)
            with silenciar_logs_red():
                try:
                    for intento in range(REINTENTOS):
                        if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL or not comprobar_internet():
                            if not SOLICITAR_INTERRUPCION and not VOLVER_MENU_PRINCIPAL:
                                preguntar_continuar_sin_internet("conexión perdida", recordar=True)
                            break
                        try:
                            with open(frag_path, "rb") as f:
                                r = requests.post(
                                    "https://api.audd.io/",
                                    data={"api_token": AUDD_API_TOKEN, "return": "apple_music,spotify"},
                                    files={"file": f},
                                    timeout=TIMEOUT_AUDD,
                                )
                            r.raise_for_status()
                            result = r.json()
                            if result and result.get("status") == "success" and result.get("result"):
                                track = result["result"]
                                coverart = ""
                                if "apple_music" in track and track["apple_music"]:
                                    raw_url = track["apple_music"].get("artwork", {}).get("url", "")
                                    coverart = normalizar_url_portada(raw_url)
                                opciones.append({
                                    "title": track.get("title"),
                                    "artist": track.get("artist"),
                                    "album": "",
                                    "year": "",
                                    "coverart": coverart,
                                    "fuente": "AudD",
                                })
                            break
                        except Exception as e:
                            if _es_error_red_o_timeout(e):
                                preguntar_continuar_sin_internet(
                                    f"red lenta ({intento + 1}/{REINTENTOS})",
                                    recordar=True,
                                )
                                if CONTINUAR_SIN_INTERNET_GLOBAL or VOLVER_MENU_PRINCIPAL:
                                    break
                            if intento < REINTENTOS - 1:
                                time.sleep(ESPERA_REINTENTO)
                finally:
                    limpiar_temporal(frag_path, es_temp)

    opciones_unicas = []
    vistos = set()
    for op in opciones:
        t = (op.get("title") or "").strip()
        a = (op.get("artist") or "").strip()
        if not t or not a:
            continue
        clave = f"{a}-{t}".lower()
        if clave not in vistos:
            vistos.add(clave)
            opciones_unicas.append({**op, "title": t, "artist": a})

    return opciones_unicas[:5]


def buscar_lrc_o_srt_local(filepath):
    carpeta = os.path.dirname(filepath)
    base = os.path.splitext(os.path.basename(filepath))[0]
    candidatos = [
        os.path.join(carpeta, f"{base}.lrc"),
        os.path.join(carpeta, f"{base}.srt"),
        os.path.expanduser(f"~/storage/downloads/{base}.lrc"),
        os.path.expanduser(f"~/storage/downloads/{base}.srt"),
    ]
    for cand in candidatos:
        if os.path.isfile(cand):
            with open(cand, "r", encoding="utf-8", errors="ignore") as f:
                contenido = f.read().strip()
            if contenido:
                return cand, contenido
    return None, None


async def get_synced_lyrics(artist, title, filepath):
    cand_local, contenido_local = buscar_lrc_o_srt_local(filepath)
    if contenido_local:
        if cand_local.lower().endswith(".srt") or "-->" in contenido_local:
            guardar_lrc_archivo(filepath, title, artist, contenido_local)
        else:
            lrc_destino = os.path.splitext(filepath)[0] + ".lrc"
            if os.path.abspath(cand_local) != os.path.abspath(lrc_destino):
                with open(lrc_destino, "w", encoding="utf-8") as f:
                    f.write(contenido_local + "\n")
        return True

    if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL or CONTINUAR_SIN_INTERNET_GLOBAL or not comprobar_internet():
        return False

    with silenciar_logs_red():
        if synced_lyrics and comprobar_internet():
            try:
                timeout = aiohttp.ClientTimeout(
                    total=TIMEOUT_LETRAS,
                    connect=TIMEOUT_HTTP,
                    sock_connect=TIMEOUT_HTTP,
                    sock_read=TIMEOUT_LETRAS,
                )
                async with aiohttp.ClientSession(
                    headers={"User-Agent": "MusicTagger/1.0"},
                    timeout=timeout,
                ) as http:
                    lyrics = await asyncio.wait_for(
                        synced_lyrics.fetch(http, title, artist),
                        timeout=TIMEOUT_LETRAS,
                    )
                    if lyrics and getattr(lyrics, "synced", None):
                        lineas = []
                        for line in lyrics.synced:
                            ms = int(line["t"])
                            mins = ms // 60000
                            secs = (ms % 60000) // 1000
                            cents = (ms % 1000) // 10
                            lineas.append(f"[{mins:02d}:{secs:02d}.{cents:02d}]{line['text']}")
                        if lineas:
                            guardar_lrc_archivo(filepath, title, artist, "\n".join(lineas))
                            return True
            except Exception:
                pass

        if sl_multi and comprobar_internet():
            try:
                lrc_found = await asyncio.wait_for(
                    asyncio.to_thread(sl_multi.search, f"{artist} {title}", synced_only=True),
                    timeout=TIMEOUT_LETRAS,
                )
                if lrc_found and lrc_found.strip():
                    guardar_lrc_archivo(filepath, title, artist, lrc_found)
                    return True
            except Exception:
                pass

        lrc_api = buscar_lrc_fallback_lrclib(artist, title)
        if lrc_api:
            guardar_lrc_archivo(filepath, title, artist, lrc_api)
            return True

    return False


def write_tags(filepath, metadata):
    ext = os.path.splitext(filepath)[1].lower()
    procedencia = (metadata.get("procedencia") or "").strip()
    try:
        if ext == ".mp3":
            audio = EasyID3(filepath)
            audio["title"] = metadata["title"]
            audio["artist"] = metadata["artist"]
            if metadata.get("album"):
                audio["album"] = metadata["album"]
            if metadata.get("year"):
                audio["date"] = metadata["year"]
            audio.save()
            if procedencia:
                id3_full = ID3(filepath)
                id3_full.delall("COMM")
                id3_full.add(
                    COMM(encoding=3, lang="spa", desc="Procedencia", text=f"Procedencia: {procedencia}")
                )
                id3_full.save()
        elif ext == ".flac":
            audio = FLAC(filepath)
            audio["title"] = [metadata["title"]]
            audio["artist"] = [metadata["artist"]]
            if metadata.get("album"):
                audio["album"] = [metadata["album"]]
            if metadata.get("year"):
                audio["date"] = [metadata["year"]]
            if procedencia:
                audio["comment"] = [f"Procedencia: {procedencia}"]
            audio.save()
        elif ext == ".m4a":
            audio = MP4(filepath)
            audio["\xa9nam"] = [metadata["title"]]
            audio["\xa9ART"] = [metadata["artist"]]
            if metadata.get("album"):
                audio["\xa9alb"] = [metadata["album"]]
            if metadata.get("year"):
                audio["\xa9day"] = [metadata["year"]]
            if procedencia:
                audio["\xa9cmt"] = [f"Procedencia: {procedencia}"]
            audio.save()
        elif ext == ".wav":
            return True
        else:
            aviso_corto("⚠️", "FORMATO NO SOPORTADO", ext)
            return False
        return True
    except Exception:
        aviso_corto("⚠️", "ERROR ETIQUETAS", "no se pudieron guardar")
        return False


def buscar_portada_local(filepath):
    carpeta = os.path.dirname(filepath)
    base = os.path.splitext(os.path.basename(filepath))[0]
    for ext in (".jpg", ".jpeg", ".png"):
        cand = os.path.join(carpeta, base + ext)
        if os.path.isfile(cand):
            with open(cand, "rb") as f:
                data = f.read()
            if data:
                return data
    return None


async def apply_changes(filepath, metadata):
    global GENIUS_DESACTIVADO

    try:
        if not write_tags(filepath, metadata):
            return False

        ext_lower = os.path.splitext(filepath)[1].lower()
        coverart_url = normalizar_url_portada(metadata.get("coverart"))
        img_data = None

        if ext_lower != ".wav":
            img_data = buscar_portada_local(filepath)
            if not img_data and not SOLICITAR_INTERRUPCION and not VOLVER_MENU_PRINCIPAL and not CONTINUAR_SIN_INTERNET_GLOBAL and comprobar_internet():
                if coverart_url:
                    try:
                        img_data = descargar_imagen_portada(coverart_url)
                    except Exception:
                        img_data = None
                if not img_data and not SOLICITAR_INTERRUPCION and not VOLVER_MENU_PRINCIPAL and comprobar_internet():
                    itunes_url = get_cover_from_itunes(metadata["artist"], metadata["title"])
                    if itunes_url:
                        try:
                            img_data = descargar_imagen_portada(itunes_url)
                        except Exception:
                            pass

            if img_data:
                try:
                    carpeta_actual = os.path.dirname(filepath)
                    nombre_base = os.path.splitext(os.path.basename(filepath))[0]
                    ruta_imagen_fisica = os.path.join(carpeta_actual, f"{nombre_base}.jpg")
                    if os.path.abspath(ruta_imagen_fisica) != os.path.abspath(filepath):
                        with open(ruta_imagen_fisica, "wb") as f:
                            f.write(img_data)

                    mime_type = "image/png" if img_data.startswith(b"\x89PNG") else "image/jpeg"
                    if ext_lower == ".mp3":
                        audio_full = ID3(filepath)
                        audio_full.delall("APIC")
                        audio_full.add(
                            APIC(encoding=3, mime=mime_type, type=3, desc="Cover", data=img_data)
                        )
                        audio_full.save()
                    elif ext_lower == ".flac":
                        audio = FLAC(filepath)
                        audio.clear_pictures()
                        pic = Picture()
                        pic.data = img_data
                        pic.type = 3
                        pic.mime = mime_type
                        audio.add_picture(pic)
                        audio.save()
                    elif ext_lower == ".m4a":
                        audio = MP4(filepath)
                        covr_type = MP4Cover.FORMAT_PNG if mime_type == "image/png" else MP4Cover.FORMAT_JPEG
                        audio["covr"] = [MP4Cover(img_data, imageformat=covr_type)]
                        audio.save()
                except Exception:
                    aviso_corto("⚠️", "PORTADA OMITIDA", "no se pudo incrustar")

        carpeta = os.path.dirname(filepath)
        ext = os.path.splitext(filepath)[1]
        nuevo_nombre = f"{limpiar_nombre(metadata['artist'])} - {limpiar_nombre(metadata['title'])}{ext}"
        nueva_ruta = os.path.join(carpeta, nuevo_nombre)

        if filepath != nueva_ruta:
            contador = 1
            while os.path.exists(nueva_ruta):
                nuevo_nombre = f"{limpiar_nombre(metadata['artist'])} - {limpiar_nombre(metadata['title'])} ({contador}){ext}"
                nueva_ruta = os.path.join(carpeta, nuevo_nombre)
                contador += 1
            os.rename(filepath, nueva_ruta)

        lrc_ok = await get_synced_lyrics(metadata["artist"], metadata["title"], nueva_ruta)

        if not lrc_ok and not SOLICITAR_INTERRUPCION and not VOLVER_MENU_PRINCIPAL and not CONTINUAR_SIN_INTERNET_GLOBAL and comprobar_internet():
            aviso_corto("🎵", "SIN LETRA .LRC", "elige una opción")
            print("   [1] SubtitleKit · [2] Transcri.io · [3] Audo")
            print("   [L] LRCLIB · [G] Genius · [0] Omitir · [M] Menú")
            op_lrc = input("   Opción: ").strip().lower()
            if op_lrc in ("m", "menu", "menú", "x", "s"):
                activar_interrupcion_por_tecla()
                escanear_multimedia_android(nueva_ruta)
                return nueva_ruta
            consulta = requests.utils.quote(f"{metadata['artist']} {metadata['title']}")
            if op_lrc in AUDIO_LRC_URLS:
                _, url_web = AUDIO_LRC_URLS[op_lrc]
                abrir_en_navegador(url_web)
                srt_dir = input("   Ruta .srt (Enter = omitir): ").strip().strip('"').strip("'")
                if srt_dir and os.path.isfile(srt_dir):
                    with open(srt_dir, "r", encoding="utf-8", errors="ignore") as f:
                        contenido = f.read()
                    if contenido.strip():
                        guardar_lrc_archivo(nueva_ruta, metadata["title"], metadata["artist"], contenido)
                elif srt_dir:
                    aviso_corto("⚠️", "ARCHIVO NO HALLADO", "letra omitida")
            elif op_lrc == "l":
                abrir_en_navegador(f"https://lrclib.net/search?q={consulta}")
            elif op_lrc == "g":
                if not GENIUS_DESACTIVADO and GENIUS_TOKEN and "TU_TOKEN_DE_GENIUS" not in GENIUS_TOKEN:
                    with silenciar_logs_red():
                        try:
                            genius = Genius(GENIUS_TOKEN, verbose=False)
                            genius.timeout = TIMEOUT_HTTP
                            genius.retries = REINTENTOS
                            genius.sleep_time = ESPERA_REINTENTO
                            song = genius.search_song(metadata["title"], metadata["artist"])
                            if song and song.lyrics:
                                txt_path = os.path.splitext(nueva_ruta)[0] + ".txt"
                                with open(txt_path, "w", encoding="utf-8") as f:
                                    f.write(f"{metadata['artist']} - {metadata['title']}\n\n{song.lyrics}")
                        except Exception as e:
                            if "401" in str(e):
                                GENIUS_DESACTIVADO = True
                        abrir_en_navegador(f"https://genius.com/search?q={consulta}")
                else:
                    abrir_en_navegador(f"https://genius.com/search?q={consulta}")

        escanear_multimedia_android(nueva_ruta)
        return nueva_ruta
    except Exception:
        aviso_corto("❌", "ERROR AL APLICAR", "revisa el archivo")
        return False


async def aplicar_con_reintento(archivo, eleccion):
    while True:
        try:
            nueva = await apply_changes(archivo, eleccion)
            if nueva:
                return ("ok", nueva)
        except Exception:
            aviso_corto("❌", "FALLO INESPERADO", "al guardar")

        if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
            return ("menu", None)

        accion = preguntar_reintentar_o_menu("guardar cambios")
        if accion == "m":
            return ("menu", None)


# ==================== MODO 2: NORMALIZACIÓN ====================

def obtener_duracion_audio(filepath):
    if shutil.which("ffprobe"):
        try:
            res = subprocess.run(
                [
                    "ffprobe", "-v", "error",
                    "-show_entries", "format=duration",
                    "-of", "default=noprint_wrappers=1:nokey=1",
                    filepath,
                ],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                check=False,
            )
            val = float((res.stdout or "").strip())
            if val > 0:
                return val
        except Exception:
            pass

    if shutil.which("ffmpeg"):
        try:
            res = subprocess.run(
                ["ffmpeg", "-i", filepath],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                check=False,
            )
            m = re.search(r"Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)", res.stdout or "")
            if m:
                h, mn, s = int(m.group(1)), int(m.group(2)), float(m.group(3))
                total = h * 3600 + mn * 60 + s
                if total > 0:
                    return total
        except Exception:
            pass
    return None


def _dibujar_barras_normalizacion(nombre_archivo, pct_archivo, pct_cola, interrumpido=False, omitido=False, error=False):
    b_arch, p_arch = _formatear_barra(pct_archivo)
    b_cola, p_cola = _formatear_barra(pct_cola)
    limpiar_pantalla()
    print(nombre_archivo)
    print(f"Archivo [{b_arch}] {p_arch:3d}%")
    print(f"Cola    [{b_cola}] {p_cola:3d}%")
    if interrumpido:
        aviso_corto("⏳", "ESPERA", "terminando pista actual", sangria="")
    elif error:
        aviso_corto("❌", "ERROR NORMALIZANDO", "fallo en pista", sangria="")
    elif omitido:
        aviso_corto("⏭️", "YA NORMALIZADO", "omitido", sangria="")
    else:
        print("Para salir presione X")


def normalizar_volumen(
    filepath,
    lufs=-16,
    quitar_silencios=False,
    fade_segundos=0.0,
    reducir_ruido=False,
    reparar_distorsion=False,
    indice_cola=0,
    total_cola=1,
    estado_cola=None,
):
    nombre_archivo = os.path.basename(filepath)
    ruta_abs = os.path.abspath(filepath)
    base_cola = (indice_cola / max(1, total_cola)) * 100.0
    peso_archivo = 100.0 / max(1, total_cola)

    if estado_cola is not None:
        estado_cola["archivo_actual"] = ruta_abs

    if es_ruta_en_normalized(ruta_abs):
        pct_fin = ((indice_cola + 1) / max(1, total_cola)) * 100.0
        _dibujar_barras_normalizacion(
            nombre_archivo,
            100.0,
            pct_fin,
            interrumpido=SOLICITAR_INTERRUPCION,
            omitido=True,
        )
        return ("omitido", ruta_abs)

    if not shutil.which("ffmpeg"):
        _dibujar_barras_normalizacion(nombre_archivo, 0.0, base_cola, error=True)
        return ("error", "ffmpeg no encontrado")

    try:
        carpeta = os.path.dirname(ruta_abs)
        ext = os.path.splitext(nombre_archivo)[1].lower()
        carpeta_norm = os.path.join(carpeta, "normalized")
        os.makedirs(carpeta_norm, exist_ok=True)
        salida = os.path.abspath(os.path.join(carpeta_norm, nombre_archivo))

        if os.path.isfile(salida) and os.path.getsize(salida) > 0:
            pct_fin = ((indice_cola + 1) / max(1, total_cola)) * 100.0
            _dibujar_barras_normalizacion(
                nombre_archivo,
                100.0,
                pct_fin,
                interrumpido=SOLICITAR_INTERRUPCION,
                omitido=True,
            )
            return ("omitido", salida)

        filtros = []
        if reparar_distorsion:
            filtros.append("adeclip=w=55:o=75:n=100")
        if reducir_ruido:
            filtros.append("afftdn=nr=10:nf=-25:tn=1")
        if quitar_silencios:
            filtros.append(
                "silenceremove=start_periods=1:start_silence=0.25:start_threshold=-45dB:"
                "stop_periods=1:stop_silence=0.25:stop_threshold=-45dB"
            )

        filtros.append(f"loudnorm=I={lufs}:TP=-1.5:LRA=11")

        if fade_segundos and fade_segundos > 0:
            d_fade = float(fade_segundos)
            filtros.append(f"afade=t=in:st=0:d={d_fade}")
            duracion = obtener_duracion_audio(ruta_abs)
            if duracion and duracion > (d_fade * 2 + 0.5):
                inicio_out = max(0.0, duracion - d_fade)
                filtros.append(f"afade=t=out:st={inicio_out:.2f}:d={d_fade}")

        cadena_filtros = ",".join(filtros)

        if ext == ".mp3":
            codec_args = ["-c:a", "libmp3lame", "-b:a", "192k"]
        elif ext == ".flac":
            codec_args = ["-c:a", "flac"]
        elif ext == ".m4a":
            codec_args = ["-c:a", "aac", "-b:a", "192k"]
        elif ext == ".wav":
            codec_args = ["-c:a", "pcm_s16le"]
        else:
            codec_args = ["-c:a", "copy"]

        duracion_total = obtener_duracion_audio(ruta_abs)
        cmd = [
            "ffmpeg", "-y", "-nostdin", "-i", ruta_abs,
            "-af", cadena_filtros,
            "-map_metadata", "0",
            "-map", "0:a", "-map", "0:v?",
            *codec_args,
            "-progress", "pipe:1", "-nostats",
            salida,
        ]

        _dibujar_barras_normalizacion(nombre_archivo, 0.0, base_cola, interrumpido=SOLICITAR_INTERRUPCION)
        proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
        )

        ultimo_pct = -1
        estado_mostrado_interrumpido = SOLICITAR_INTERRUPCION
        with EscuchaTeclaX():
            if proc.stdout:
                while True:
                    linea = proc.stdout.readline()
                    if not linea:
                        break
                    linea = linea.strip()
                    if linea.startswith("out_time_ms="):
                        try:
                            ms = int(linea.split("=", 1)[1])
                            if duracion_total and duracion_total > 0 and ms > 0:
                                pct_a = min(99.0, ((ms / 1_000_000.0) / duracion_total) * 100.0)
                                cambio_interrupcion = SOLICITAR_INTERRUPCION != estado_mostrado_interrumpido
                                if int(pct_a) != ultimo_pct or cambio_interrupcion:
                                    ultimo_pct = int(pct_a)
                                    estado_mostrado_interrumpido = SOLICITAR_INTERRUPCION
                                    pct_c = base_cola + (pct_a / 100.0) * peso_archivo
                                    _dibujar_barras_normalizacion(
                                        nombre_archivo,
                                        pct_a,
                                        pct_c,
                                        interrumpido=SOLICITAR_INTERRUPCION,
                                    )
                        except ValueError:
                            pass
                    elif linea == "progress=end":
                        pct_c = ((indice_cola + 1) / max(1, total_cola)) * 100.0
                        _dibujar_barras_normalizacion(
                            nombre_archivo,
                            100.0,
                            pct_c,
                            interrumpido=SOLICITAR_INTERRUPCION,
                        )

        rc = proc.wait()
        if rc != 0:
            _dibujar_barras_normalizacion(nombre_archivo, 0.0, base_cola, error=True)
            return ("error", f"ffmpeg devolvió código {rc}")

        pct_final_cola = ((indice_cola + 1) / max(1, total_cola)) * 100.0
        _dibujar_barras_normalizacion(
            nombre_archivo,
            100.0,
            pct_final_cola,
            interrumpido=SOLICITAR_INTERRUPCION,
        )
        escanear_multimedia_android(salida)
        return ("ok", salida)
    except Exception as e:
        _dibujar_barras_normalizacion(nombre_archivo, 0.0, base_cola, error=True)
        return ("error", str(e) or "error al normalizar")


def _guardar_reporte_errores_normalizacion(
    carpeta_base,
    total_archivos,
    procesados,
    omitidos_ya_norm,
    errores_norm,
    interrumpido=False,
):
    ruta_txt = _resolver_ruta_reporte(carpeta_base, "errores_normalizacion.txt")
    try:
        with open(ruta_txt, "w", encoding="utf-8") as f:
            f.write("RESUMEN DE NORMALIZACIÓN Y ARCHIVOS CON ERROR\n")
            f.write("=" * 72 + "\n")
            f.write(f"Total detectados : {total_archivos}\n")
            f.write(f"Procesados     : {procesados}\n")
            f.write(f"Ya normalizados : {omitidos_ya_norm}\n")
            f.write(f"Con error      : {len(errores_norm)}\n")
            f.write(f"Estado cierre  : {'Interrumpido' if interrumpido else 'Completado'}\n\n")
            f.write("ARCHIVOS CON ERROR (RUTA COMPLETA):\n")
            f.write("-" * 72 + "\n")
            if errores_norm:
                for item in errores_norm:
                    f.write(f"- {item['ruta']} | Motivo: {item['motivo']}\n")
            else:
                f.write("Ninguno.\n")
        return ruta_txt
    except OSError:
        return None


def _mostrar_resumen_final_normalizacion(
    carpeta_base,
    total_archivos,
    procesados,
    omitidos_ya_norm,
    errores_norm,
    interrumpido=False,
    pausar=True,
):
    ruta_txt = _guardar_reporte_errores_normalizacion(
        carpeta_base=carpeta_base,
        total_archivos=total_archivos,
        procesados=procesados,
        omitidos_ya_norm=omitidos_ya_norm,
        errores_norm=errores_norm,
        interrumpido=interrumpido,
    )

    limpiar_pantalla()
    print("Resumen final de normalización")
    print("=" * 40)
    if interrumpido:
        print("  Estado          : Proceso interrumpido")
    print(f"  Procesados      : {procesados}/{total_archivos}")
    print(f"  Ya normalizados : {omitidos_ya_norm}")
    print(f"  Con error       : {len(errores_norm)}")

    if errores_norm:
        print("\nArchivos con error (ruta completa):")
        for idx_e, item in enumerate(errores_norm, 1):
            print(f"  [{idx_e}] {item['ruta']} ({item['motivo']})")
    else:
        print("\nSin errores en archivos.")

    if ruta_txt:
        print(f"\nErrores guardados en: {ruta_txt}")
    else:
        aviso_corto("⚠️", "REPORTE TXT", "no se pudo guardar", sangria="")

    if pausar and sys.stdin.isatty():
        try:
            input("\nPresiona Enter para volver al menú principal...")
        except EOFError:
            pass


def _registrar_error_en_lista(errores_lista, ruta_abs, motivo):
    if not ruta_abs:
        return
    ruta_limpia = os.path.abspath(ruta_abs)
    if not any(e["ruta"] == ruta_limpia for e in errores_lista):
        errores_lista.append({"ruta": ruta_limpia, "motivo": motivo})


def _emitir_resumen_abrupto_normalizacion(motivo="cierre abrupto del proceso"):
    global ESTADO_NORMALIZACION_ACTIVO
    st = ESTADO_NORMALIZACION_ACTIVO
    if not st or st.get("resumen_mostrado"):
        return
    st["resumen_mostrado"] = True
    actual = st.get("archivo_actual")
    if actual and actual not in st.get("completados_set", set()):
        _registrar_error_en_lista(st["errores"], actual, motivo)
    _mostrar_resumen_final_normalizacion(
        carpeta_base=st.get("carpeta_base", ""),
        total_archivos=st.get("total", 0),
        procesados=st.get("procesados", 0),
        omitidos_ya_norm=st.get("omitidos", 0),
        errores_norm=st.get("errores", []),
        interrumpido=True,
        pausar=False,
    )


def _manejador_senal_abrupta(signum, frame):
    global SOLICITAR_INTERRUPCION, VOLVER_MENU_PRINCIPAL
    SOLICITAR_INTERRUPCION = True
    VOLVER_MENU_PRINCIPAL = True
    _emitir_resumen_abrupto_normalizacion(f"señal {signum}")
    sys.exit(1)


def modo_normalizar():
    global VOLVER_MENU_PRINCIPAL, ESTADO_NORMALIZACION_ACTIVO
    reiniciar_interrupcion()

    while True:
        if not shutil.which("ffmpeg"):
            limpiar_pantalla()
            aviso_corto("❌", "FALTA FFMPEG", "instala ffmpeg en Termux", sangria="")
            if preguntar_reintentar_o_menu("ffmpeg no encontrado", sangria="") == "m":
                return
            continue

        limpiar_pantalla()
        print("Normalización (excluye 'normalized')  |  Para salir presione X")
        print("  [1] Carpeta")
        print("  [2] Un archivo")
        print("  [3] Varios archivos")
        opcion = input("Elige (1, 2 o 3): ").strip().lower()
        if opcion in ("x", "s", "m"):
            VOLVER_MENU_PRINCIPAL = True
            return

        archivos = []
        if opcion == "1":
            ruta_carpeta = input("Carpeta: ").strip().strip('"').strip("'")
            if ruta_carpeta.lower() in ("x", "m"):
                VOLVER_MENU_PRINCIPAL = True
                return
            if os.path.isdir(ruta_carpeta) and not es_ruta_en_normalized(ruta_carpeta):
                archivos = recolectar_audios_carpeta(ruta_carpeta, EXTENSIONES_ETIQUETADO)
            else:
                if preguntar_reintentar_o_menu("carpeta no válida o normalized", sangria="") == "m":
                    return
                continue
        elif opcion == "2":
            ruta_archivo = input("Archivo: ").strip().strip('"').strip("'")
            if ruta_archivo.lower() in ("x", "m"):
                VOLVER_MENU_PRINCIPAL = True
                return
            if os.path.isfile(ruta_archivo) and not es_ruta_en_normalized(ruta_archivo):
                archivos.append(os.path.abspath(ruta_archivo))
            else:
                if preguntar_reintentar_o_menu("archivo no válido o en normalized", sangria="") == "m":
                    return
                continue
        elif opcion == "3":
            print("Una ruta por línea (Enter vacío = iniciar, X = menú):")
            while True:
                ruta_archivo = input("Ruta: ").strip().strip('"').strip("'")
                if ruta_archivo.lower() in ("x", "m"):
                    VOLVER_MENU_PRINCIPAL = True
                    return
                if not ruta_archivo:
                    break
                if os.path.isfile(ruta_archivo) and not es_ruta_en_normalized(ruta_archivo):
                    archivos.append(os.path.abspath(ruta_archivo))
                else:
                    aviso_corto("⚠️", "RUTA OMITIDA", "no válida o en normalized", sangria="")
        else:
            if preguntar_reintentar_o_menu("opción inválida", sangria="") == "m":
                return
            continue

        if not archivos:
            if preguntar_reintentar_o_menu("sin archivos de audio", sangria="") == "m":
                return
            continue

        print("\nNivel LUFS: [1] -14  [2] -16 (defecto)  [3] -18")
        lufs_op = input("Elige: ").strip().lower()
        if lufs_op in ("x", "m"):
            VOLVER_MENU_PRINCIPAL = True
            return
        if lufs_op == "1":
            lufs = -14
        elif lufs_op == "3":
            lufs = -18
        else:
            lufs = -16

        reducir_ruido = input("Reducir ruido de fondo (s/n) [n]: ").strip().lower() == "s"
        reparar_distorsion = input("Reparar distorsión ligera (s/n) [n]: ").strip().lower() == "s"
        quitar_silencios = input("Quitar silencios inicio/fin (s/n) [n]: ").strip().lower() == "s"

        fade_segundos = 0.0
        if input("Desvanecimiento inicio/fin (s/n) [n]: ").strip().lower() == "s":
            seg_txt = input("Segundos [2]: ").strip().replace(",", ".")
            if not seg_txt:
                fade_segundos = 2.0
            else:
                try:
                    val_f = float(seg_txt)
                    fade_segundos = val_f if val_f > 0 else 2.0
                except ValueError:
                    aviso_corto("⚠️", "VALOR AJUSTADO", "usando 2s", sangria="")
                    fade_segundos = 2.0

        total = len(archivos)
        carpeta_base = os.path.dirname(os.path.abspath(archivos[0]))
        estado_cola = {
            "carpeta_base": carpeta_base,
            "total": total,
            "procesados": 0,
            "omitidos": 0,
            "errores": [],
            "archivo_actual": None,
            "completados_set": set(),
            "interrumpido": False,
            "resumen_mostrado": False,
        }
        ESTADO_NORMALIZACION_ACTIVO = estado_cola

        idx = 0
        try:
            while idx < total:
                ruta_actual = os.path.abspath(archivos[idx])
                estado_cola["archivo_actual"] = ruta_actual
                if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
                    VOLVER_MENU_PRINCIPAL = True
                    estado_cola["interrumpido"] = True
                    _registrar_error_en_lista(estado_cola["errores"], ruta_actual, "proceso interrumpido")
                    break
                estado_norm, info_norm = normalizar_volumen(
                    ruta_actual,
                    lufs=lufs,
                    quitar_silencios=quitar_silencios,
                    fade_segundos=fade_segundos,
                    reducir_ruido=reducir_ruido,
                    reparar_distorsion=reparar_distorsion,
                    indice_cola=idx,
                    total_cola=total,
                    estado_cola=estado_cola,
                )
                if estado_norm == "ok":
                    estado_cola["procesados"] += 1
                    estado_cola["completados_set"].add(ruta_actual)
                    estado_cola["archivo_actual"] = None
                    idx += 1
                elif estado_norm == "omitido":
                    estado_cola["omitidos"] += 1
                    estado_cola["completados_set"].add(ruta_actual)
                    estado_cola["archivo_actual"] = None
                    idx += 1
                else:
                    _registrar_error_en_lista(estado_cola["errores"], ruta_actual, str(info_norm))
                    if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
                        VOLVER_MENU_PRINCIPAL = True
                        estado_cola["interrumpido"] = True
                        break
                    accion = preguntar_reintentar_o_menu(f"normalizar {os.path.basename(ruta_actual)}", sangria="")
                    if accion == "m":
                        VOLVER_MENU_PRINCIPAL = True
                        estado_cola["interrumpido"] = True
                        break
        except KeyboardInterrupt:
            estado_cola["interrumpido"] = True
            _registrar_error_en_lista(estado_cola["errores"], estado_cola.get("archivo_actual"), "interrumpido por usuario")
        except Exception as e:
            estado_cola["interrumpido"] = True
            _registrar_error_en_lista(estado_cola["errores"], estado_cola.get("archivo_actual"), str(e) or "error inesperado")
        finally:
            if not estado_cola["resumen_mostrado"]:
                estado_cola["resumen_mostrado"] = True
                _mostrar_resumen_final_normalizacion(
                    carpeta_base=estado_cola["carpeta_base"],
                    total_archivos=estado_cola["total"],
                    procesados=estado_cola["procesados"],
                    omitidos_ya_norm=estado_cola["omitidos"],
                    errores_norm=estado_cola["errores"],
                    interrumpido=estado_cola["interrumpido"],
                    pausar=True,
                )
            ESTADO_NORMALIZACION_ACTIVO = None

        VOLVER_MENU_PRINCIPAL = True
        return


# ==================== MODO 3: DUPLICADOS DE AUDIO ====================

def _rutas_dispositivo_audio():
    """Devuelve las rutas raíz del dispositivo a escanear (excluyendo siempre 'normalized')."""
    if IS_TERMUX:
        candidatos = [
            os.path.expanduser("~/storage/shared"),
            os.path.expanduser("~/storage/music"),
            os.path.expanduser("~/storage/downloads"),
            os.path.expanduser("~/storage/external-1"),
            "/sdcard",
            "/storage/emulated/0",
        ]
        raices = []
        vistos = set()
        for c in candidatos:
            if c and os.path.isdir(c) and not es_ruta_en_normalized(c):
                real = os.path.realpath(c)
                if real not in vistos:
                    vistos.add(real)
                    raices.append(c)
        if raices:
            return raices
        return [os.path.expanduser("~")]
    if os.name == "nt":
        unidades = []
        for letra in "CDEFGHIJKLMNOPQRSTUVWXYZ":
            u = f"{letra}:\\"
            if os.path.isdir(u):
                unidades.append(u)
        return unidades or [os.path.expanduser("~")]
    return ["/"]


def _hash_archivo_audio(filepath):
    h = hashlib.sha256()
    with open(filepath, "rb") as f:
        while True:
            bloque = f.read(65536)
            if not bloque:
                break
            h.update(bloque)
    return h.hexdigest()


def _guardar_reporte_duplicados(grupos_duplicados):
    ruta_reporte = _resolver_ruta_reporte("", "duplicados_audio.txt")
    try:
        with open(ruta_reporte, "w", encoding="utf-8") as f:
            f.write("LISTADO DE ARCHIVOS DE AUDIO DUPLICADOS (EXCLUYE CARPETA 'normalized')\n")
            f.write("=" * 72 + "\n\n")
            for idx_g, grupo in enumerate(grupos_duplicados, 1):
                f.write(f"Grupo {idx_g} ({len(grupo)} copias):\n")
                for ruta_f in grupo:
                    try:
                        mb = os.path.getsize(ruta_f) / (1024 * 1024)
                        f.write(f"  - {os.path.abspath(ruta_f)} ({mb:.2f} MB)\n")
                    except OSError:
                        f.write(f"  - {os.path.abspath(ruta_f)}\n")
                f.write("\n")
        return ruta_reporte
    except OSError:
        return None


def _dibujar_progreso_duplicados(etapa, pct_etapa, pct_cola, detalle=""):
    limpiar_pantalla()
    print("Duplicados de audio (excluye 'normalized')  |  Para salir presione X")
    if detalle:
        print(f"   {detalle}")
    _imprimir_barra_proceso(etapa, pct_etapa, pct_cola)


def modo_buscar_duplicados():
    global VOLVER_MENU_PRINCIPAL
    reiniciar_interrupcion()

    while True:
        _dibujar_progreso_duplicados("Escaneo", 0.0, 0.0, "Buscando pistas en el dispositivo...")
        raices = _rutas_dispositivo_audio()

        archivos_audio = []
        vistos_reales = set()
        error_escaneo = False
        try:
            with EscuchaTeclaX():
                total_raices = max(1, len(raices))
                for idx_r, raiz in enumerate(raices):
                    if es_ruta_en_normalized(raiz):
                        continue
                    pct_r = ((idx_r + 1) / total_raices) * 100.0
                    _dibujar_progreso_duplicados("Escaneo", pct_r, pct_r * 0.4, f"Carpeta: {raiz}")
                    for dirpath, dirnames, filenames in os.walk(raiz):
                        dirnames[:] = [d for d in dirnames if d.lower() != "normalized"]
                        if es_ruta_en_normalized(dirpath):
                            continue
                        if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
                            break
                        for fn in filenames:
                            if fn.lower().endswith(EXTENSIONES_SOPORTADAS):
                                full = os.path.abspath(os.path.join(dirpath, fn))
                                if es_ruta_en_normalized(full):
                                    continue
                                real = os.path.realpath(full)
                                if real in vistos_reales:
                                    continue
                                if not os.path.islink(full) and os.path.isfile(full):
                                    vistos_reales.add(real)
                                    archivos_audio.append(full)
                    if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
                        break
        except Exception:
            error_escaneo = True

        if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
            VOLVER_MENU_PRINCIPAL = True
            return

        if error_escaneo:
            if preguntar_reintentar_o_menu("escaneo de carpetas", sangria="") == "m":
                return
            continue

        if not archivos_audio:
            limpiar_pantalla()
            aviso_corto("📭", "SIN AUDIO", "no se hallaron pistas", sangria="")
            if preguntar_reintentar_o_menu("sin audios encontrados", sangria="") == "m":
                return
            continue

        por_tamano = {}
        for f in archivos_audio:
            try:
                sz = os.path.getsize(f)
                if sz > 0:
                    por_tamano.setdefault(sz, []).append(f)
            except OSError:
                pass

        candidatos_hash = [ruta for lista in por_tamano.values() if len(lista) >= 2 for ruta in lista]
        total_cand = max(1, len(candidatos_hash))
        grupos_duplicados = []
        procesados_hash = 0

        with EscuchaTeclaX():
            for sz, lista in por_tamano.items():
                if len(lista) < 2:
                    continue
                if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
                    break
                por_hash = {}
                for ruta in lista:
                    if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
                        break
                    procesados_hash += 1
                    pct_h = (procesados_hash / total_cand) * 100.0
                    pct_c = 40.0 + (pct_h * 0.6)
                    _dibujar_progreso_duplicados("Hash", pct_h, pct_c, os.path.basename(ruta))
                    try:
                        digest = _hash_archivo_audio(ruta)
                        por_hash.setdefault(digest, []).append(os.path.abspath(ruta))
                    except OSError:
                        pass
                for digest, dupes in por_hash.items():
                    if len(dupes) >= 2:
                        grupos_duplicados.append(sorted(dupes))

        if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
            VOLVER_MENU_PRINCIPAL = True
            return

        _dibujar_progreso_duplicados("Hash", 100.0, 100.0, "Revisión completada")

        if not grupos_duplicados:
            limpiar_pantalla()
            aviso_corto("✨", "SIN DUPLICADOS", "todo limpio", sangria="")
            if preguntar_reintentar_o_menu("sin duplicados encontrados", sangria="") == "m":
                return
            continue

        ruta_reporte = _guardar_reporte_duplicados(grupos_duplicados)

        for idx_g, grupo in enumerate(grupos_duplicados, 1):
            limpiar_pantalla()
            print(f"Duplicado {idx_g}/{len(grupos_duplicados)} (revisión manual)  |  Para salir presione X")
            if ruta_reporte:
                print(f"Lista: {ruta_reporte}\n")
            for i_f, ruta_f in enumerate(grupo, 1):
                try:
                    mb = os.path.getsize(ruta_f) / (1024 * 1024)
                    print(f"  [{i_f}] {ruta_f} ({mb:.2f} MB)")
                except OSError:
                    print(f"  [{i_f}] {ruta_f}")

            resp = input("\n[Enter] Siguiente · [M] Menú principal: ").strip().lower()
            if resp in ("m", "menu", "menú", "x", "s"):
                activar_interrupcion_por_tecla()
                VOLVER_MENU_PRINCIPAL = True
                return

        VOLVER_MENU_PRINCIPAL = True
        return


# ==================== MODO 1: ETIQUETAR ====================

def _guardar_reporte_errores_etiquetado(
    carpeta_base,
    total_archivos,
    procesados,
    saltados,
    ignorados,
    archivos_error,
):
    ruta_txt = _resolver_ruta_reporte(carpeta_base, "errores_etiquetado.txt")
    try:
        with open(ruta_txt, "w", encoding="utf-8") as f:
            f.write("RESUMEN DE ETIQUETADO Y ARCHIVOS CON ERROR\n")
            f.write("=" * 72 + "\n")
            f.write(f"Total detectados : {total_archivos}\n")
            f.write(f"Procesados     : {procesados}\n")
            f.write(f"Saltados       : {saltados}\n")
            f.write(f"Ignorados      : {ignorados}\n")
            f.write(f"Con error      : {len(archivos_error)}\n\n")
            f.write("ARCHIVOS CON ERROR (RUTA COMPLETA):\n")
            f.write("-" * 72 + "\n")
            if archivos_error:
                for item in archivos_error:
                    f.write(f"- {item['ruta']} | Motivo: {item['motivo']}\n")
            else:
                f.write("Ninguno.\n")
        return ruta_txt
    except OSError:
        return None


def _mostrar_resumen_final_etiquetado(
    carpeta_base,
    total_archivos,
    procesados,
    saltados,
    ignorados,
    archivos_error,
):
    ruta_txt = _guardar_reporte_errores_etiquetado(
        carpeta_base=carpeta_base,
        total_archivos=total_archivos,
        procesados=procesados,
        saltados=saltados,
        ignorados=ignorados,
        archivos_error=archivos_error,
    )

    limpiar_pantalla()
    print("Resumen final de etiquetado")
    print("=" * 40)
    print(f"  Procesados : {procesados}/{total_archivos}")
    print(f"  Saltados   : {saltados}")
    print(f"  Ignorados  : {ignorados}")
    print(f"  Con error  : {len(archivos_error)}")

    if archivos_error:
        print("\nArchivos con error (ruta completa):")
        for idx_e, item in enumerate(archivos_error, 1):
            print(f"  [{idx_e}] {item['ruta']} ({item['motivo']})")
    else:
        print("\nSin errores en archivos.")

    if ruta_txt:
        print(f"\nGuardado en: {ruta_txt}")
    else:
        aviso_corto("⚠️", "REPORTE TXT", "no se pudo guardar", sangria="")

    if sys.stdin.isatty():
        try:
            input("\nPresiona Enter para volver al menú principal...")
        except EOFError:
            pass


def _dibujar_encabezado_etiquetar(indice, total, nombre_archivo, pct_archivo, pct_cola):
    limpiar_pantalla()
    print(f"{indice}/{total}: {nombre_archivo}  |  Para salir presione X")
    _imprimir_barra_proceso("Archivo", pct_archivo, pct_cola)


async def modo_etiquetar():
    global CONTINUAR_SIN_INTERNET_GLOBAL, VOLVER_MENU_PRINCIPAL
    CONTINUAR_SIN_INTERNET_GLOBAL = None
    reiniciar_interrupcion()

    while True:
        limpiar_pantalla()
        print("Etiquetar (excluye 'normalized')  |  Para salir presione X")
        print("  [1] Carpeta")
        print("  [2] Un archivo")
        print("  [3] Varios archivos")
        opcion = input("Elige (1, 2 o 3): ").strip().lower()
        if opcion in ("x", "s", "m"):
            VOLVER_MENU_PRINCIPAL = True
            return

        archivos = []
        if opcion == "1":
            ruta_carpeta = input("Carpeta: ").strip().strip('"').strip("'")
            if ruta_carpeta.lower() in ("x", "m"):
                VOLVER_MENU_PRINCIPAL = True
                return
            if os.path.isdir(ruta_carpeta) and not es_ruta_en_normalized(ruta_carpeta):
                archivos = recolectar_audios_carpeta(ruta_carpeta, EXTENSIONES_ETIQUETADO)
            else:
                if preguntar_reintentar_o_menu("carpeta no válida o normalized", sangria="") == "m":
                    return
                continue
        elif opcion == "2":
            ruta_archivo = input("Archivo: ").strip().strip('"').strip("'")
            if ruta_archivo.lower() in ("x", "m"):
                VOLVER_MENU_PRINCIPAL = True
                return
            if os.path.isfile(ruta_archivo) and not es_ruta_en_normalized(ruta_archivo):
                archivos.append(os.path.abspath(ruta_archivo))
            else:
                if preguntar_reintentar_o_menu("archivo no válido o en normalized", sangria="") == "m":
                    return
                continue
        elif opcion == "3":
            print("Una ruta por línea (Enter vacío = iniciar, X = menú):")
            while True:
                ruta_archivo = input("Ruta: ").strip().strip('"').strip("'")
                if ruta_archivo.lower() in ("x", "m"):
                    VOLVER_MENU_PRINCIPAL = True
                    return
                if not ruta_archivo:
                    break
                if os.path.isfile(ruta_archivo) and not es_ruta_en_normalized(ruta_archivo):
                    archivos.append(os.path.abspath(ruta_archivo))
                else:
                    aviso_corto("⚠️", "RUTA OMITIDA", "no válida o en normalized", sangria="")
        else:
            if preguntar_reintentar_o_menu("opción inválida", sangria="") == "m":
                return
            continue

        if not archivos:
            if preguntar_reintentar_o_menu("sin archivos de audio", sangria="") == "m":
                return
            continue

        break

    total_archivos = len(archivos)
    peso_archivo = 100.0 / max(1, total_archivos)
    carpeta_base = os.path.dirname(os.path.abspath(archivos[0]))
    catalogo_offline = cargar_catalogo_offline(carpeta_base)
    archivo_memoria = os.path.join(carpeta_base, ".revisadas.txt")
    revisadas = set()
    if os.path.exists(archivo_memoria):
        with open(archivo_memoria, "r", encoding="utf-8") as f:
            revisadas = {line.strip() for line in f if line.strip()}

    procesados = 0
    saltados = 0
    ignorados = 0
    archivos_error = []

    def _registrar_error(ruta_abs, motivo):
        _registrar_error_en_lista(archivos_error, ruta_abs, motivo)

    for i, archivo in enumerate(archivos, 1):
        ruta_abs = os.path.abspath(archivo)
        base_cola = ((i - 1) / max(1, total_archivos)) * 100.0
        pct_fin_item = (i / max(1, total_archivos)) * 100.0

        if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
            VOLVER_MENU_PRINCIPAL = True
            break

        if es_ruta_en_normalized(ruta_abs):
            ignorados += 1
            continue

        nombre_original = os.path.basename(ruta_abs)

        if nombre_original in revisadas:
            _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 50.0, base_cola + peso_archivo * 0.5)
            rev_resp = input("Ya revisado. ¿Repetir? (s/n): ").strip().lower()
            if rev_resp in ("x", "m"):
                VOLVER_MENU_PRINCIPAL = True
                break
            if rev_resp != "s":
                ignorados += 1
                _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 100.0, pct_fin_item)
                continue

        _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 25.0, base_cola + peso_archivo * 0.25)

        opciones = []
        while True:
            try:
                opciones = get_all_options(ruta_abs, catalogo_offline=catalogo_offline)
                break
            except Exception as e:
                if _es_error_red_o_timeout(e):
                    _alerta_red("sin red · modo offline")
                else:
                    aviso_corto("🔎", "SIN METADATOS", "error al leer")
                if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
                    opciones = None
                    break
                accion = preguntar_reintentar_o_menu("buscar metadatos")
                if accion == "m":
                    _registrar_error(ruta_abs, "interrumpido al buscar metadatos")
                    _mostrar_resumen_final_etiquetado(
                        carpeta_base, total_archivos, procesados, saltados, ignorados, archivos_error
                    )
                    VOLVER_MENU_PRINCIPAL = True
                    return

        if VOLVER_MENU_PRINCIPAL or opciones is None:
            if VOLVER_MENU_PRINCIPAL:
                break
            _registrar_error(ruta_abs, "error al leer metadatos")
            saltados += 1
            _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 100.0, pct_fin_item)
            continue

        _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 65.0, base_cola + peso_archivo * 0.65)

        if opciones:
            print("\n   Opciones:")
            for idx, op in enumerate(opciones, 1):
                extra = f" | {op.get('album', '')}" if op.get("album") else ""
                extra += f" | {op.get('year', '')}" if op.get("year") else ""
                extra += f" | Proc: {op.get('procedencia', '')}" if op.get("procedencia") else ""
                print(f"   [{idx}] {op['artist']} - {op['title']}{extra} ({op['fuente']})")
        else:
            print()
            aviso_corto("🔎", "SIN METADATOS", "usa [O] o [P]")

        print("   [0] Saltar · [O] Offline/Proc · [P] Manual/Proc")
        print("   [N] AHA Music · [V] Más iTunes · [M] Buscar iTunes")
        print("   [X] Menú principal")

        salir_por_menu = False
        while True:
            if SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
                VOLVER_MENU_PRINCIPAL = True
                salir_por_menu = True
                break

            resp = input("\n   Elige: ").strip().lower()

            if resp in ("x", "s", "m"):
                activar_interrupcion_por_tecla()
                VOLVER_MENU_PRINCIPAL = True
                salir_por_menu = True
                break
            elif resp == "0":
                saltados += 1
                _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 100.0, pct_fin_item)
                break
            elif resp == "o":
                consulta_off = input("   Buscar offline (Enter = nombre): ").strip()
                res_off = buscar_en_catalogo_offline(catalogo_offline, nombre_original, consulta_off)
                tags_loc = leer_metadatos_internos(ruta_abs)
                lista_off = []
                if tags_loc:
                    lista_off.append(tags_loc)
                lista_off.extend(res_off)
                if not lista_off:
                    if preguntar_reintentar_o_menu("sin metadatos offline") == "m":
                        _registrar_error(ruta_abs, "sin metadatos offline")
                        salir_por_menu = True
                        break
                    continue
                for idx, op in enumerate(lista_off, 1):
                    extra = f" | {op.get('album', '')}" if op.get("album") else ""
                    extra += f" | Proc: {op.get('procedencia', '')}" if op.get("procedencia") else ""
                    print(f"   [{idx}] {op['artist']} - {op['title']}{extra} ({op['fuente']})")
                sub_off = input("   Número (0 = cancelar): ").strip()
                if sub_off.isdigit() and 1 <= int(sub_off) <= len(lista_off):
                    eleccion = preparar_metadata_con_procedencia(lista_off[int(sub_off) - 1], pedir_si_falta=True)
                    _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 85.0, base_cola + peso_archivo * 0.85)
                    estado, nueva = await aplicar_con_reintento(ruta_abs, eleccion)
                    if estado == "menu":
                        _registrar_error(ruta_abs, "interrumpido al guardar")
                        salir_por_menu = True
                        break
                    if estado == "ok" and nueva:
                        procesados += 1
                        with open(archivo_memoria, "a", encoding="utf-8") as f:
                            f.write(f"{os.path.basename(nueva)}\n")
                        _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 100.0, pct_fin_item)
                    else:
                        _registrar_error(ruta_abs, "fallo al aplicar etiquetas")
                        saltados += 1
                    break
            elif resp == "n":
                if not comprobar_internet(forzar=True):
                    preguntar_continuar_sin_internet("sin red para AHA Music")
                    if VOLVER_MENU_PRINCIPAL:
                        salir_por_menu = True
                        break
                    continue
                abrir_en_navegador(AHA_UPLOAD_URL)
            elif resp == "p":
                tit = input("   Título: ").strip()
                art = input("   Artista: ").strip()
                alb = input("   Álbum (Enter = omitir): ").strip()
                proc = input("   Procedencia (Enter = omitir): ").strip()
                if tit and art:
                    eleccion = {
                        "title": tit,
                        "artist": art,
                        "album": alb,
                        "year": "",
                        "procedencia": proc,
                        "coverart": "",
                        "fuente": "Manual / Offline",
                    }
                    _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 85.0, base_cola + peso_archivo * 0.85)
                    estado, nueva = await aplicar_con_reintento(ruta_abs, eleccion)
                    if estado == "menu":
                        _registrar_error(ruta_abs, "interrumpido al guardar")
                        salir_por_menu = True
                        break
                    if estado == "ok" and nueva:
                        procesados += 1
                        with open(archivo_memoria, "a", encoding="utf-8") as f:
                            f.write(f"{os.path.basename(nueva)}\n")
                        _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 100.0, pct_fin_item)
                    else:
                        _registrar_error(ruta_abs, "fallo al aplicar etiquetas")
                        saltados += 1
                    break
                else:
                    if preguntar_reintentar_o_menu("datos incompletos") == "m":
                        _registrar_error(ruta_abs, "datos manuales incompletos")
                        salir_por_menu = True
                        break
            elif resp == "v":
                if not comprobar_internet(forzar=True):
                    preguntar_continuar_sin_internet("sin red para iTunes")
                    if VOLVER_MENU_PRINCIPAL:
                        salir_por_menu = True
                        break
                    continue
                query = nombre_original.rsplit(".", 1)[0].replace("-", " ")
                opciones_itunes = buscar_en_itunes(query, limite=10)
                if opciones_itunes:
                    for idx, op in enumerate(opciones_itunes, 1):
                        print(f"   [{idx}] {op['artist']} - {op['title']} | {op.get('album', '')}")
                    sub_resp = input("   Número (0 = volver): ").strip()
                    if sub_resp.isdigit() and 1 <= int(sub_resp) <= len(opciones_itunes):
                        eleccion = opciones_itunes[int(sub_resp) - 1]
                        _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 85.0, base_cola + peso_archivo * 0.85)
                        estado, nueva = await aplicar_con_reintento(ruta_abs, eleccion)
                        if estado == "menu":
                            _registrar_error(ruta_abs, "interrumpido al guardar")
                            salir_por_menu = True
                            break
                        if estado == "ok" and nueva:
                            procesados += 1
                            with open(archivo_memoria, "a", encoding="utf-8") as f:
                                f.write(f"{os.path.basename(nueva)}\n")
                            _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 100.0, pct_fin_item)
                        else:
                            _registrar_error(ruta_abs, "fallo al aplicar etiquetas")
                            saltados += 1
                        break
                else:
                    if preguntar_reintentar_o_menu("sin resultados en iTunes") == "m":
                        _registrar_error(ruta_abs, "sin resultados en iTunes")
                        salir_por_menu = True
                        break
            elif resp == "m":
                if not comprobar_internet(forzar=True):
                    preguntar_continuar_sin_internet("sin red para buscar")
                    if VOLVER_MENU_PRINCIPAL:
                        salir_por_menu = True
                        break
                    continue
                texto_busqueda = input("   Canción o artista: ").strip()
                if not texto_busqueda:
                    if preguntar_reintentar_o_menu("búsqueda vacía") == "m":
                        _registrar_error(ruta_abs, "búsqueda vacía")
                        salir_por_menu = True
                        break
                    continue
                resultados_itunes = buscar_en_itunes(texto_busqueda, limite=5)
                if not resultados_itunes:
                    if preguntar_reintentar_o_menu("sin resultados en iTunes") == "m":
                        _registrar_error(ruta_abs, "sin resultados en iTunes")
                        salir_por_menu = True
                        break
                    continue
                for idx, r in enumerate(resultados_itunes, 1):
                    print(f"   [{idx}] {r['artist']} - {r['title']} | {r.get('album', '')}")
                resp_itunes = input("   Número (0 = cancelar): ").strip()
                if resp_itunes.isdigit() and 1 <= int(resp_itunes) <= len(resultados_itunes):
                    eleccion = resultados_itunes[int(resp_itunes) - 1]
                    _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 85.0, base_cola + peso_archivo * 0.85)
                    estado, nueva = await aplicar_con_reintento(ruta_abs, eleccion)
                    if estado == "menu":
                        _registrar_error(ruta_abs, "interrumpido al guardar")
                        salir_por_menu = True
                        break
                    if estado == "ok" and nueva:
                        procesados += 1
                        with open(archivo_memoria, "a", encoding="utf-8") as f:
                            f.write(f"{os.path.basename(nueva)}\n")
                        _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 100.0, pct_fin_item)
                    else:
                        _registrar_error(ruta_abs, "fallo al aplicar etiquetas")
                        saltados += 1
                    break
            elif resp.isdigit() and 1 <= int(resp) <= len(opciones):
                eleccion = opciones[int(resp) - 1]
                if eleccion.get("fuente") in ("Tags Locales", "Catálogo Offline"):
                    eleccion = preparar_metadata_con_procedencia(eleccion, pedir_si_falta=True)
                _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 85.0, base_cola + peso_archivo * 0.85)
                estado, nueva = await aplicar_con_reintento(ruta_abs, eleccion)
                if estado == "menu":
                    _registrar_error(ruta_abs, "interrumpido al guardar")
                    salir_por_menu = True
                    break
                if estado == "ok" and nueva:
                    procesados += 1
                    with open(archivo_memoria, "a", encoding="utf-8") as f:
                        f.write(f"{os.path.basename(nueva)}\n")
                    _dibujar_encabezado_etiquetar(i, total_archivos, nombre_original, 100.0, pct_fin_item)
                else:
                    _registrar_error(ruta_abs, "fallo al aplicar etiquetas")
                    saltados += 1
                break
            else:
                if preguntar_reintentar_o_menu("opción inválida") == "m":
                    _registrar_error(ruta_abs, "opción inválida")
                    salir_por_menu = True
                    break

        if salir_por_menu or SOLICITAR_INTERRUPCION or VOLVER_MENU_PRINCIPAL:
            VOLVER_MENU_PRINCIPAL = True
            break

    _mostrar_resumen_final_etiquetado(
        carpeta_base=carpeta_base,
        total_archivos=total_archivos,
        procesados=procesados,
        saltados=saltados,
        ignorados=ignorados,
        archivos_error=archivos_error,
    )
    VOLVER_MENU_PRINCIPAL = True


# ==================== MENÚ PRINCIPAL ====================

async def menu_principal():
    global VOLVER_MENU_PRINCIPAL
    while True:
        limpiar_pantalla()
        estado_red = "Conectado" if comprobar_internet(forzar=True) else "Sin internet"
        print(f"Music Tagger ({estado_red})  |  Para salir presione X")
        print("  [1] Etiquetar")
        print("  [2] Normalizar volumen")
        print("  [3] Buscar archivo de audio duplicado")
        print("  [4] Salir (o X)")

        VOLVER_MENU_PRINCIPAL = False
        reiniciar_interrupcion()
        op = input("\nElige: ").strip().lower()

        if op == "1":
            await modo_etiquetar()
        elif op == "2":
            modo_normalizar()
        elif op == "3":
            modo_buscar_duplicados()
        elif op in ("4", "x", "s"):
            limpiar_pantalla()
            break


if __name__ == "__main__":
    for _sig in (signal.SIGINT, signal.SIGTERM):
        try:
            signal.signal(_sig, _manejador_senal_abrupta)
        except Exception:
            pass
    try:
        asyncio.run(menu_principal())
    except KeyboardInterrupt:
        _emitir_resumen_abrupto_normalizacion("interrumpido por usuario")
