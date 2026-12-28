# -*- coding: utf-8 -*-
"""AllFreeSites — catalogo su invito e pannello privato su Render + Upstash.
Avvio di produzione tramite Gunicorn, un solo worker.
Nessun segreto è contenuto nel codice.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
from html.parser import HTMLParser
import base64
import csv
import hashlib
import hmac
import io
from http.cookies import SimpleCookie, CookieError
import ipaddress
import json
import os
import re
import secrets
import socket
import threading
import time
import unicodedata
from urllib.parse import urljoin, urlsplit, quote
from urllib.request import Request, build_opener, HTTPRedirectHandler

MAX_SITI = 50
INTERVALLO_SECONDI = 300
LIMITE_BYTES = 12 * 1024 * 1024
CHIAVE_DB = "link-automatici-v1:config"
CATEGORIE = {"sport":"Sport", "film-tv":"Film e Serie TV"}

BLOCCHI = {"address", "article", "aside", "blockquote", "br", "dd", "div",
           "dl", "dt", "footer", "form", "h1", "h2", "h3", "h4", "h5", "h6",
           "header", "hr", "li", "main", "nav", "ol", "p", "section",
           "table", "tbody", "td", "th", "tr", "ul"}
IGNORATI = {"head", "script", "style", "template", "noscript", "svg"}


def parole(testo):
    testo = unicodedata.normalize("NFKD", testo.casefold())
    testo = "".join(c for c in testo if not unicodedata.combining(c))
    return re.findall(r"[^\W_]+", testo, re.UNICODE)


class LettoreHTML(HTMLParser):
    """Registra testo leggibile e posizione dei collegamenti nel documento."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.testo = []
        self.link = []
        self.attivo = None
        self.base = None
        self.ignora = []

    def separa(self):
        if self.attivo is None and self.testo and self.testo[-1] is not None:
            self.testo.append(None)

    def chiudi_link(self):
        if self.attivo is not None:
            href, inizio = self.attivo
            self.link.append((href, inizio, len(self.testo)))
            self.attivo = None

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == "base" and attrs.get("href") and self.base is None:
            self.base = attrs["href"]

        if self.ignora:
            if tag == self.ignora[-1]:
                self.ignora.append(tag)
            return
        if tag in IGNORATI:
            self.ignora = [tag]
            return
        if tag in BLOCCHI:
            self.separa()
        if tag == "a":
            self.chiudi_link()
            if attrs.get("href"):
                self.attivo = (attrs["href"], len(self.testo))

    def handle_startendtag(self, tag, attrs):
        self.handle_starttag(tag, attrs)
        self.handle_endtag(tag)

    def handle_endtag(self, tag):
        if self.ignora:
            if tag == self.ignora[-1]:
                self.ignora.pop()
            return
        if tag == "a":
            self.chiudi_link()
        if tag in BLOCCHI:
            self.separa()

    def handle_data(self, data):
        if not self.ignora:
            self.testo.extend(parole(data))


def indirizzo_web(url):
    try:
        if not isinstance(url, str) or re.search(r"[\s\x00-\x1f\x7f]", url):
            return False
        parti = urlsplit(url)
        return (parti.scheme in ("https", "http") and bool(parti.hostname)
                and parti.username is None and parti.password is None)
    except ValueError:
        return False


def trova_link(html, url_pagina, frase, parola):
    """Restituisce l'href reale solo se la parola linkata compare nella frase."""
    bersaglio = parole(parola)
    contesto = parole(frase)
    if not bersaglio or not contesto:
        raise ValueError("Impostazioni: frase e parola non possono essere vuote.")

    parser = LettoreHTML()
    parser.feed(html)
    parser.close()
    parser.chiudi_link()

    base = urljoin(url_pagina, parser.base) if parser.base else url_pagina
    candidati = set()

    for href, inizio, fine in parser.link:
        if parser.testo[inizio:fine] != bersaglio:
            continue
        if not href.strip() or href.strip().startswith("#"):
            continue

        primo = max(0, fine - len(contesto))
        ultimo = min(inizio, len(parser.testo) - len(contesto))
        for i in range(primo, ultimo + 1):
            if parser.testo[i:i + len(contesto)] == contesto:
                url = urljoin(base, href)
                if indirizzo_web(url):
                    candidati.add(url)
                break

    if not candidati:
        raise LookupError("Frase o collegamento non trovato nella pagina.")
    if len(candidati) > 1:
        raise LookupError("La frase corrisponde a più link diversi: usa una frase più specifica.")
    return candidati.pop()


def verifica_fonte_pubblica(url):
    if not indirizzo_web(url):
        raise ValueError("Indirizzo web non valido.")
    parti = urlsplit(url)
    host = parti.hostname
    porta = parti.port or (443 if parti.scheme == "https" else 80)
    if porta not in (80, 443):
        raise ValueError("Sono consentite soltanto le porte web pubbliche 80 e 443.")
    indirizzi = socket.getaddrinfo(host, porta, type=socket.SOCK_STREAM)
    if not indirizzi or any(not ipaddress.ip_address(x[4][0]).is_global for x in indirizzi):
        raise ValueError("Gli indirizzi locali, privati o riservati non sono consentiti online.")


class RedirectPubblico(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        verifica_fonte_pubblica(newurl)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


class NessunRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


OPENER_FONTI = build_opener(RedirectPubblico())
OPENER_DB = build_opener(NessunRedirect())


def leggi_pagina(sito):
    sorgente = sito["url"]
    verifica_fonte_pubblica(sorgente)
    richiesta = Request(sorgente, headers={
        "User-Agent": "LinkAutomatico/Render/1.0 (public hyperlink monitor)",
        "Accept": "text/html,application/xhtml+xml"
    })
    with OPENER_FONTI.open(richiesta, timeout=25) as risposta:
        url_finale = risposta.geturl()
        if not indirizzo_web(url_finale):
            raise ValueError("Il sito ha reindirizzato a un indirizzo non supportato.")
        dati = risposta.read(LIMITE_BYTES + 1)
        if len(dati) > LIMITE_BYTES:
            raise ValueError("La pagina supera il limite di 12 MB.")
        charset = risposta.headers.get_content_charset()
    if not charset:
        meta = re.search(rb"""charset\s*=\s*["']?([a-zA-Z0-9._-]+)""", dati[:8192], re.I)
        charset = meta.group(1).decode("ascii") if meta else "utf-8"
    try:
        html = dati.decode(charset)
    except (UnicodeError, LookupError):
        html = dati.decode("windows-1252", errors="replace")
    return trova_link(html, url_finale, sito["frase"], sito["parola"])


def leggi_con_browser(sito):
    raise RuntimeError("La modalità JavaScript non è disponibile nella versione Render standard. Disattivala se il link è già presente nell'HTML.")

CAMPI = ["titolo", "url", "frase", "parola", "testo_pubblicato", "testo_link", "categoria", "browser"]


def parti_pubblicate(sito):
    """Il testo mostrato è libero: non deve coincidere con il testo originale."""
    testo = sito.get("testo_pubblicato", "").strip()
    label = sito.get("testo_link", "").strip()

    if testo:
        # Qualsiasi testo scelto dall'utente è cliccabile per intero.
        # Soltanto se sceglie una parte precisa e questa compare nel testo,
        # rendiamo cliccabile esclusivamente quella parte.
        if label:
            m = re.search(re.escape(label), testo, re.I)
            if m:
                return {"prima": testo[:m.start()], "cliccabile": m.group(), "dopo": testo[m.end():]}
        return {"prima": "", "cliccabile": testo, "dopo": ""}

    if label:
        return {"prima": "", "cliccabile": label, "dopo": ""}

    # Se entrambi i campi sono vuoti, mostra la frase originale.
    testo = sito["frase"]
    m = re.search(re.escape(sito["parola"]), testo, re.I)
    if m:
        return {"prima": testo[:m.start()], "cliccabile": m.group(), "dopo": testo[m.end():]}
    return {"prima": "", "cliccabile": testo, "dopo": ""}


def pulisci_sito(sito, numero):
    if not isinstance(sito, dict):
        raise ValueError(f"Sito {numero}: formato non valido.")
    dati = {}
    for c in CAMPI[:-1]:
        v = sito.get(c, "")
        if v is None:
            v = ""
        if not isinstance(v, str):
            raise ValueError(f"Sito {numero}: campo {c} non valido.")
        dati[c] = v.strip()
    if not any(dati.values()):
        return None  # Le righe completamente vuote non contano.
    if not indirizzo_web(dati["url"]):
        raise ValueError(f"Sito {numero}: inserisci un URL completo http:// o https://.")
    if any(len(dati[c]) > 2000 for c in CAMPI[:-1]):
        raise ValueError(f"Sito {numero}: un campo è troppo lungo (massimo 2000 caratteri).")
    if not dati["titolo"]:
        dati["titolo"] = urlsplit(dati["url"]).hostname
    frase = parole(dati["frase"])
    parola = parole(dati["parola"])
    if not frase or not parola:
        raise ValueError(f"Sito {numero}: compila frase e testo del collegamento.")
    if not any(frase[i:i+len(parola)] == parola for i in range(len(frase)-len(parola)+1)):
        raise ValueError(f"Sito {numero}: la frase deve contenere il testo del collegamento.")
    categoria = dati["categoria"].casefold()
    alias = {"": "", "sport": "sport", "film-tv": "film-tv", "film e serie tv": "film-tv"}
    if categoria not in alias:
        raise ValueError(f"Sito {numero}: categoria non valida.")
    dati["categoria"] = alias[categoria]
    dati["browser"] = str(sito.get("browser", "")).strip().lower() in {"true","1","sì","si","yes","x"}
    dati["id"] = hashlib.sha256(json.dumps(dati, sort_keys=True, ensure_ascii=False).encode()).hexdigest()[:24]
    return dati


def valida_siti(lista):
    if not isinstance(lista, list):
        raise ValueError("La lista dei siti non è valida.")
    risultato = [s for i, a in enumerate(lista, 1) if (s := pulisci_sito(a, i)) is not None]
    if len(risultato) > MAX_SITI:
        raise ValueError(f"Puoi configurare al massimo {MAX_SITI} siti.")
    if len({s["id"] for s in risultato}) != len(risultato):
        raise ValueError("Hai inserito due siti con impostazioni identiche.")
    return risultato


def leggi_csv_testo(testo):
    if not isinstance(testo, str) or len(testo) > 1024 * 1024:
        raise ValueError("File CSV non valido o troppo grande.")
    testo = testo.lstrip("\ufeff")
    prima = testo.splitlines()[0] if testo.splitlines() else ""
    if not prima.strip():
        raise ValueError("File CSV vuoto o senza intestazione.")
    r = csv.DictReader(io.StringIO(testo), delimiter=";" if ";" in prima else ",")
    if not {"url", "frase", "parola"}.issubset(set(r.fieldnames or [])):
        raise ValueError("Intestazione CSV non valida. Usa il file siti.csv del programma locale.")
    return valida_siti(list(r))


def esporta_csv(lista):
    f = io.StringIO(newline="")
    w = csv.DictWriter(f, fieldnames=CAMPI, delimiter=";")
    w.writeheader()
    for sito in lista:
        w.writerow({c: ("si" if sito[c] else "") if c == "browser" else sito.get(c, "") for c in CAMPI})
    return "\ufeff" + f.getvalue()


def variabili():
    user = os.environ.get("APP_USERNAME", "sara").strip()
    password = os.environ.get("APP_PASSWORD", "")
    url = os.environ.get("UPSTASH_REDIS_REST_URL", "").strip().rstrip("/")
    token = os.environ.get("UPSTASH_REDIS_REST_TOKEN", "").strip()
    if not user or ":" in user or len(password) < 12:
        raise RuntimeError("Imposta APP_USERNAME e una APP_PASSWORD di almeno 12 caratteri.")
    parti = urlsplit(url)
    if (parti.scheme != "https" or not parti.hostname or
            not parti.hostname.endswith(".upstash.io") or parti.username or
            parti.password or parti.path or parti.query or parti.fragment or not token):
        raise RuntimeError("Imposta URL REST e token di Upstash.")
    return user, password, url, token


def redis(*comando):
    _, _, url, token = variabili()
    body = json.dumps(list(comando), ensure_ascii=False).encode("utf-8")
    req = Request(url, data=body, method="POST", headers={
        "Authorization": "Bearer " + token,
        "Content-Type": "application/json",
        "User-Agent": "LinkAutomatico-Render/1.0"
    })
    try:
        with OPENER_DB.open(req, timeout=12) as risposta:
            x = json.load(risposta)
        if "error" in x or "result" not in x:
            raise OSError("Risposta non valida dal database.")
        return x["result"]
    except Exception as e:
        # Non esporre credenziali o URL riservati.
        raise OSError("Database Upstash non raggiungibile o credenziali non valide.") from e


def leggi_database():
    raw = redis("GET", CHIAVE_DB)
    if raw is None:
        return [], 0
    dati = json.loads(raw)
    if not isinstance(dati, dict) or not isinstance(dati.get("versione"), int):
        raise ValueError("Configurazione del database non valida.")
    return valida_siti(dati["siti"]), dati["versione"]


def salva_database(lista, rev):
    dati = {"versione": rev, "siti": [{c: s.get(c, "") for c in CAMPI} for s in lista]}
    if redis("SET", CHIAVE_DB, json.dumps(dati, ensure_ascii=False)) != "OK":
        raise OSError("Salvataggio non riuscito.")


def ora():
    return datetime.now().astimezone().isoformat(timespec="seconds")


def attesa():
    return {"stato":"attesa", "link":None, "controllato":None, "messaggio":None}


lock = threading.RLock()
evento = threading.Event()
siti = []
risultati = {}
versione = 0
in_corso = False
TOKEN = secrets.token_urlsafe(32)
AUTH_TOKEN = secrets.token_urlsafe(32)


def leggi_sito(sito):
    try:
        link = leggi_con_browser(sito) if sito["browser"] else leggi_pagina(sito)
        print("[OK] Collegamento recuperato.", flush=True)
        return {"stato":"ok", "link":link, "controllato":ora(), "messaggio":None}
    except Exception as errore:
        msg = str(errore).strip() or type(errore).__name__
        print("[ERRORE] Un collegamento non è stato recuperato.", flush=True)
        return {"stato":"errore", "link":None, "controllato":ora(), "messaggio":msg[:600]}


def aggiorna_un_ciclo():
    global in_corso
    with lock:
        copia = list(siti)
        in_corso = bool(copia)
    if not copia:
        return
    try:
        # Richieste indipendenti: un sito lento o non disponibile non blocca il risultato degli altri.
        with ThreadPoolExecutor(max_workers=6) as pool:
            lavori = {pool.submit(leggi_sito, s):s for s in copia}
            for futuro in as_completed(lavori):
                sito = lavori[futuro]
                esito = futuro.result()
                with lock:
                    if any(s["id"] == sito["id"] for s in siti):
                        risultati[sito["id"]] = esito
    finally:
        with lock:
            in_corso = False


def aggiorna():
    while True:
        evento.clear()
        aggiorna_un_ciclo()
        evento.wait(max(30, INTERVALLO_SECONDI))


def stato_completo():
    with lock:
        return {"siti":[{**s, **risultati.get(s["id"], attesa()),
                         "visualizzazione":parti_pubblicate(s)} for s in siti],
                "versione":versione, "in_corso":in_corso, "massimo":MAX_SITI}


def cambia_siti(lista, versione_client):
    global siti, risultati, versione
    nuovi = valida_siti(lista)
    with lock:
        if versione_client != versione:
            raise ValueError("L'elenco è stato modificato. Ricarica la pagina e riprova.")
        nuova_versione = versione + 1
        # Aggiorna la memoria solo dopo aver salvato correttamente sul database.
        salva_database(nuovi, nuova_versione)
        siti = nuovi
        risultati = {s["id"]:risultati.get(s["id"],attesa()) for s in siti}
        versione = nuova_versione
    evento.set()
    return stato_completo()


init_lock = threading.Lock()
pronto = False

# ----- Autenticazione riservata all'amministratore -----
TTL_ADMIN = 8 * 3600
rate_lock = threading.Lock()
rate_buckets = {}


def inizializza():
    global pronto, siti, versione, risultati
    if pronto:
        return
    with init_lock:
        if pronto:
            return
        variabili()
        lista, rev = leggi_database()
        with lock:
            siti = lista
            versione = rev
            risultati = {s["id"]:attesa() for s in siti}
        threading.Thread(target=aggiorna, daemon=True).start()
        pronto = True


warmup_lock = threading.Lock()
warmup_in_corso = False


def avvia_in_background():
    global warmup_in_corso
    with warmup_lock:
        if pronto or warmup_in_corso:
            return
        warmup_in_corso = True
    def lavoro():
        global warmup_in_corso
        try:
            inizializza()
        except Exception as errore:
            print("Inizializzazione rinviata:",str(errore),flush=True)
        finally:
            with warmup_lock:
                warmup_in_corso = False
    threading.Thread(target=lavoro,daemon=True).start()


def confronta(a, b):
    return hmac.compare_digest(str(a).encode("utf-8"), str(b).encode("utf-8"))


def limita(environ, azione, account=""):
    """Limiti di abuso a breve termine per un piccolo servizio privato."""
    adesso = time.monotonic()
    ip = (environ.get("HTTP_X_FORWARDED_FOR", "").split(",")[-1].strip()
          or environ.get("REMOTE_ADDR", "unknown"))[:100]
    chiavi = [(azione+":ip:"+ip, 12 if azione=="login" else 5)]
    if account:
        chiavi.append((azione+":account:"+hashlib.sha256(account.encode()).hexdigest()[:20], 12))
    chiavi.append((azione+":global", 100))
    with rate_lock:
        for k in list(rate_buckets):
            rate_buckets[k] = [t for t in rate_buckets[k] if adesso-t < 600]
            if not rate_buckets[k]:
                del rate_buckets[k]
        if len(rate_buckets)>=4000:
            return False
        if any(len(rate_buckets.get(k, []))>=lim for k,lim in chiavi):
            return False
        for k,_ in chiavi:
            rate_buckets.setdefault(k,[]).append(adesso)
    return True


def b64e(value):
    return base64.urlsafe_b64encode(value).decode("ascii").rstrip("=")


def b64d(value):
    return base64.urlsafe_b64decode(value+"="*((-len(value))%4))


def chiave_sessioni():
    user,pwd,_,token=variabili()
    return hmac.new(token.encode("utf-8"), ("allfreesites-session-v2:"+user+":"+pwd).encode("utf-8"), hashlib.sha256).digest()


def crea_sessione(role, username):
    if role != "admin":
        raise ValueError("Accesso non valido.")
    payload=b64e(json.dumps({"role":"admin","u":username,"rev":0,"uid":"","exp":int(time.time())+TTL_ADMIN,
                            "nonce":secrets.token_urlsafe(16)},separators=(",",":")).encode("utf-8"))
    firma=b64e(hmac.new(chiave_sessioni(),payload.encode("ascii"),hashlib.sha256).digest())
    return payload+"."+firma,TTL_ADMIN


def sessione(environ, role):
    if role != "admin":
        return None
    try:
        jar=SimpleCookie()
        jar.load(environ.get("HTTP_COOKIE",""))
        s=jar["afs_admin"].value
        if len(s)>2048:
            return None
        payload,firma=s.split(".",1)
        expected=b64e(hmac.new(chiave_sessioni(),payload.encode("ascii"),hashlib.sha256).digest())
        if not hmac.compare_digest(firma,expected):
            return None
        d=json.loads(b64d(payload))
        if d["role"]!="admin" or d["exp"]<=int(time.time()):
            return None
        return d if confronta(d["u"],variabili()[0]) else None
    except (ValueError,TypeError,KeyError,AttributeError,CookieError,UnicodeError):
        return None


def header_cookie(role, value="", ttl=0):
    return ("Set-Cookie",f"afs_admin={value}; Path=/; Max-Age={ttl}; Secure; HttpOnly; SameSite=Lax")


# ----- Password monouso e dispositivi autorizzati -----
# Le chiavi sono separate dal database dei siti: l'aggiornamento non cancella i link.
CHIAVE_INVITI = "link-automatici-v1:inviti-v3:attivi"
CHIAVE_USATI = "link-automatici-v1:inviti-v3:emessi"
CHIAVE_DISPOSITIVI = "link-automatici-v1:inviti-v3:dispositivi"
COOKIE_DISPOSITIVO = "__Host-afs_device"
TTL_DISPOSITIVO = 365 * 86400
ALFABETO_INVITI = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"

# Le due operazioni Lua sono atomiche sul database, anche se due browser
# tentano di riscattare lo stesso codice nello stesso istante.
LUA_GENERA = """
if redis.call('SADD', KEYS[1], ARGV[1]) == 0 then
    return 0
end
redis.call('HSET', KEYS[2], ARGV[1], ARGV[2])
return 1
"""
LUA_RISCATTA = """
if redis.call('HEXISTS', KEYS[1], ARGV[1]) == 0 then
    return 0
end
if redis.call('HSETNX', KEYS[2], ARGV[2], ARGV[3]) == 0 then
    return -1
end
redis.call('HDEL', KEYS[1], ARGV[1])
return 1
"""


def digest_token(testo):
    return hashlib.sha256(testo.encode("ascii")).hexdigest()


def normalizza_codice(valore):
    if not isinstance(valore, str):
        raise ValueError("La password deve contenere 8 caratteri.")
    codice=valore.strip().upper()
    if len(codice)!=8 or any(c not in ALFABETO_INVITI for c in codice):
        raise ValueError("La password deve contenere 8 caratteri validi.")
    return codice


def normalizza_nome(valore):
    if not isinstance(valore,str):
        raise ValueError("Inserisci un nome utente.")
    nome=valore.strip()
    if not 1<=len(nome)<=60 or any(unicodedata.category(c).startswith("C") for c in nome):
        raise ValueError("Inserisci un nome utente da 1 a 60 caratteri.")
    return nome


def nuovo_invito():
    for _ in range(20):
        codice="".join(secrets.choice(ALFABETO_INVITI) for _ in range(8))
        record={"password":codice,"creato":ora()}
        # Il digest nell'insieme degli emessi impedisce di rigenerare un codice
        # già consumato o cancellato, senza conservare la password in chiaro.
        esito=redis("EVAL",LUA_GENERA,2,CHIAVE_USATI,CHIAVE_INVITI,digest_token(codice),json.dumps(record,ensure_ascii=False))
        if esito==1:
            return record
    raise OSError("Impossibile generare un codice univoco.")


def riscatta_invito(nome,codice):
    nome=normalizza_nome(nome)
    codice=normalizza_codice(codice)
    for _ in range(4):
        token=secrets.token_urlsafe(32)
        id_device=digest_token(token)
        record={"nome":nome,"creato":ora()}
        esito=redis("EVAL",LUA_RISCATTA,2,CHIAVE_INVITI,CHIAVE_DISPOSITIVI,digest_token(codice),id_device,json.dumps(record,ensure_ascii=False))
        if esito==1:
            return token
        if esito==0:
            return None
        if esito!=-1:
            raise OSError("Risposta non valida durante l'attivazione.")
    raise OSError("Impossibile autorizzare il dispositivo.")


def sessione_dispositivo(environ):
    try:
        jar=SimpleCookie()
        jar.load(environ.get("HTTP_COOKIE",""))
        token=jar[COOKIE_DISPOSITIVO].value
        if not re.fullmatch(r"[A-Za-z0-9_-]{43}",token):
            return None
    except (KeyError,ValueError,TypeError,CookieError):
        return None
    # Non cacheare l'autorizzazione: una revoca blocca le richieste successive.
    raw=redis("HGET",CHIAVE_DISPOSITIVI,digest_token(token))
    if raw is None:
        return None
    record=json.loads(raw)
    if not isinstance(record,dict) or not isinstance(record.get("nome"),str):
        raise OSError("Record dispositivo non valido.")
    return token


def cookie_dispositivo(token="",ttl=0):
    return ("Set-Cookie",f"{COOKIE_DISPOSITIVO}={token}; Path=/; Max-Age={ttl}; Secure; HttpOnly; SameSite=Lax")


def accesso_catalogo(environ):
    # L'amministratore può vedere il catalogo senza consumare un invito.
    if sessione(environ,"admin"):
        return True,[]
    token=sessione_dispositivo(environ)
    return (True,[cookie_dispositivo(token,TTL_DISPOSITIVO)]) if token else (False,[])


def leggi_hash(chiave):
    raw=redis("HGETALL",chiave)
    if raw is None or raw==[]:
        return {}
    if isinstance(raw,dict):
        return raw
    if isinstance(raw,list) and len(raw)%2==0:
        return dict(zip(raw[::2],raw[1::2]))
    raise OSError("Risposta database non valida.")


def elenco_accessi():
    inviti=[]
    for _,valore in leggi_hash(CHIAVE_INVITI).items():
        d=json.loads(valore)
        inviti.append({"password":d["password"],"creato":d["creato"]})
    dispositivi=[]
    for ident,valore in leggi_hash(CHIAVE_DISPOSITIVI).items():
        d=json.loads(valore)
        dispositivi.append({"id":ident,"nome":d["nome"],"creato":d["creato"]})
    inviti.sort(key=lambda i:i["creato"],reverse=True)
    dispositivi.sort(key=lambda i:i["creato"],reverse=True)
    return {"password":inviti,"utenti":dispositivi}


def elimina_invito(codice):
    codice=normalizza_codice(codice)
    return bool(redis("HDEL",CHIAVE_INVITI,digest_token(codice)))


def revoca_dispositivo(ident):
    if not isinstance(ident,str) or not re.fullmatch(r"[0-9a-f]{64}",ident):
        raise ValueError("Dispositivo non valido.")
    return bool(redis("HDEL",CHIAVE_DISPOSITIVI,ident))


def catalogo():
    """Solo titoli, testo pubblicato e link di destinazione, non impostazioni di ricerca."""
    with lock:
        gruppi={k:[] for k in CATEGORIE}
        for s in siti:
            cat=s.get("categoria","")
            if cat not in gruppi:
                continue
            r=risultati.get(s["id"],attesa())
            gruppi[cat].append({"id":s["id"],"titolo":s["titolo"],
                "visualizzazione":parti_pubblicate(s),
                "link":r["link"] if r["stato"]=="ok" and indirizzo_web(r["link"]) else None,
                "disponibile":r["stato"]=="ok" and indirizzo_web(r["link"]),"stato":r["stato"],"controllato":r["controllato"]})
        return {"categorie":[{"id":k,"nome":CATEGORIE[k],"siti":gruppi[k]} for k in CATEGORIE]}


PAGINA_ADMIN = r"""<!doctype html>
<html lang="it">
<head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>I miei collegamenti — Versione online</title>
<style>
:root{color-scheme:light;--ink:#17212b;--muted:#667383;--line:#e1e6ec;--blue:#2459ba;--bg:#f4f6f9;--white:#fff}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 system-ui,-apple-system,Segoe UI,sans-serif}
main{max-width:1000px;margin:auto;padding:36px 22px 60px}h1{font-size:clamp(25px,4vw,36px);letter-spacing:-.04em;margin:0}h2{font-size:19px;margin:0 0 16px}
header{display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap;margin-bottom:24px}
.sub{color:var(--muted);font-size:13px;margin:3px 0 0}.actions{display:flex;gap:8px;flex-wrap:wrap}
button{border:1px solid var(--line);border-radius:8px;background:var(--white);padding:10px 14px;font:inherit;font-weight:600;cursor:pointer;color:var(--ink)}
button:hover{background:#edf1f7}button:disabled{opacity:.5;cursor:default}.primary{background:var(--blue);border-color:var(--blue);color:white}.primary:hover{background:#19479a}
.panel,.card{background:white;border:1px solid var(--line);border-radius:13px;padding:20px;box-shadow:0 2px 6px #152b4110}
.panel{margin-bottom:20px}.fields{display:grid;grid-template-columns:1fr 1fr;gap:15px}.wide{grid-column:1/-1}
label{display:block;font-weight:600;font-size:13px}input[type=text],input[type=url],select{display:block;width:100%;margin-top:5px;border:1px solid #cbd4df;border-radius:7px;padding:11px 12px;font:inherit;color:var(--ink)}
input:focus{outline:2px solid #9bbaf2;outline-offset:1px}.note{font-weight:400;color:var(--muted);font-size:12px}.check{display:flex;align-items:center;gap:8px;margin-top:3px}
.form-foot{display:flex;gap:8px;justify-content:flex-end;margin-top:17px}
#messaggio{min-height:22px;color:#a72b2b;font-size:13px;margin-bottom:4px}#messaggio.ok{color:#197449}
#lista{display:grid;gap:10px}.card{display:flex;justify-content:space-between;gap:14px;align-items:center;min-width:0}.info{min-width:0;flex:1}
h3{font-size:17px;margin:0 0 5px;overflow-wrap:anywhere}.frase{margin:0 0 6px;overflow-wrap:anywhere;font-size:15px}a[href]{color:var(--blue);text-decoration:underline;font-weight:650}a:not([href]){color:inherit;text-decoration:none}
.meta{color:var(--muted);font-size:12px;overflow-wrap:anywhere}.meta.errore{color:#a72b2b}.meta.ok{color:#197449}.edit{display:flex;gap:6px;flex-wrap:wrap}.edit button{padding:7px 9px;font-size:13px}.danger{color:#a72b2b}
.empty{padding:45px 20px;text-align:center;border:1px dashed #cbd4df;border-radius:12px;color:var(--muted);background:#fafbfd}.empty strong{display:block;color:var(--ink);margin-bottom:5px}
[hidden]{display:none!important}@media(max-width:620px){main{padding:22px 14px}.fields{grid-template-columns:1fr}.card{align-items:flex-start;flex-direction:column}.panel,.card{padding:16px}}
.tag-cat{display:inline-block;margin:0 0 6px;padding:3px 8px;border-radius:20px;background:#edf2f8;color:#36516d;font-size:12px;font-weight:600}.user-row{display:flex;align-items:center;justify-content:space-between;gap:12px;border-top:1px solid var(--line);padding:14px 0;flex-wrap:wrap}.user-row p{margin:0}.user-status{color:var(--muted);font-size:13px}.user-row button{font-size:13px;padding:7px 10px}.navlink{display:inline-block;color:var(--blue);text-decoration:none;font-size:13px}.user-row .actions{gap:6px}

.accessi-head{display:flex;align-items:flex-start;justify-content:space-between;gap:12px;flex-wrap:wrap;margin-bottom:12px}.accessi-head h2{margin-bottom:4px}.accessi-grid{display:grid;grid-template-columns:1fr 1fr;gap:16px;margin-top:12px}.accessi-box{padding:16px;border:1px solid var(--line);border-radius:11px;background:#fafbfd;min-width:0}.accessi-box h3{display:flex;gap:9px;align-items:center;margin-bottom:12px;font-size:15px}.numeretto{font-size:12px;background:#e8edf5;border-radius:20px;padding:2px 8px;color:#42546a}.accessi-row{border-top:1px solid var(--line);padding:11px 0;display:flex;justify-content:space-between;align-items:center;gap:9px;flex-wrap:wrap}.accessi-info{min-width:0;flex:1}.nome-device{font-weight:700;overflow-wrap:anywhere}.codice-invito{font:700 19px/1.35 ui-monospace,SFMono-Regular,Consolas,monospace;letter-spacing:1.6px;color:#203b6a}.accessi-empty{font-size:13px;color:var(--muted);padding:10px 0}.accessi-row .edit{flex-shrink:0}.accessi-row button{font-size:12px;padding:7px 9px}#msg-accessi:empty{display:none}@media(max-width:760px){.accessi-grid{grid-template-columns:1fr}}
</style></head>
<body><main>
<header>
<div><h1>I miei collegamenti</h1><p id="contatore" class="sub">Pannello amministratore · Caricamento…</p><a class="navlink" href="/" target="_blank" rel="noopener">Apri il catalogo</a></div>
<div class="actions"><button id="utenti-password" type="button" aria-expanded="false" aria-controls="pannello-accessi">Utenti e password</button><button id="logout-admin" type="button">Esci</button><button id="importa" type="button">Importa CSV</button><button id="esporta" type="button">Esporta CSV</button><button id="aggiorna" type="button">Aggiorna tutti</button><button id="aggiungi" class="primary" type="button">+ Aggiungi sito</button></div>
</header>
<input id="filecsv" type="file" accept=".csv,text/csv" hidden>
<div id="messaggio" role="status" aria-live="polite"></div>
<section id="pannello-accessi" class="panel" hidden>
 <div class="accessi-head"><div><h2>Utenti e password</h2><p class="sub">Ogni password è valida per un solo dispositivo. Quando viene usata, scompare dalla lista.</p></div><button id="genera-password" class="primary" type="button">+ Genera password</button></div>
 <p id="msg-accessi" class="sub" role="status" aria-live="polite"></p>
 <div class="accessi-grid">
  <div class="accessi-box"><h3>Password utilizzabili <span id="conta-password" class="numeretto">0</span></h3><div id="lista-password" class="accessi-list"></div></div>
  <div class="accessi-box"><h3>Utenti autorizzati <span id="conta-utenti" class="numeretto">0</span></h3><div id="lista-dispositivi" class="accessi-list"></div></div>
 </div>
</section>
<section id="editor" class="panel" hidden>
<h2 id="editor-titolo">Aggiungi sito</h2>
<form id="modulo"><div class="fields">
<label>Titolo<input type="text" name="titolo" placeholder="Il nome che vuoi mostrare" maxlength="2000"></label>
<label>Categoria<select name="categoria" required><option value="">Scegli categoria</option><option value="sport">Sport</option><option value="film-tv">Film e Serie TV</option></select></label>
<label class="wide">Indirizzo del sito<input type="url" name="url" required placeholder="https://esempio.it/pagina" maxlength="2000"></label>
<label class="wide">Frase da cercare nel sito<input type="text" name="frase" required placeholder="Il catalogo aggiornato è disponibile qui" maxlength="2000"></label>
<label class="wide">Testo esatto del collegamento sul sito originale<input type="text" name="parola" required placeholder="Malaga" maxlength="2000"></label>
<label>Testo da visualizzare <span class="note">(facoltativo)</span><input type="text" name="testo_pubblicato" placeholder="Es. Città" maxlength="2000"><span class="note">Scrivi ciò che vuoi: il testo sarà interamente cliccabile.</span></label>
<label>Solo una parte del testo cliccabile <span class="note">(facoltativo)</span><input type="text" name="testo_link" placeholder="Es. Città" maxlength="2000"><span class="note">Lascia vuoto per rendere cliccabile tutto il testo. Se la parte scelta non compare, resta tutto cliccabile.</span></label>
<label class="check wide"><input type="checkbox" name="browser"> Modalità JavaScript <span class="note">(non disponibile in questa configurazione Render)</span></label>
</div><div class="form-foot"><button id="annulla" type="button">Annulla</button><button id="salva" class="primary" type="submit">Salva sito</button></div></form>
</section>
<section id="lista" aria-label="Elenco dei collegamenti"></section>
</main><script>
const TOKEN = "__TOKEN__";
let dati={siti:[],versione:0,massimo:50,in_corso:false}, modificaId=null, occupato=false;
const $=id=>document.getElementById(id);
const campi=["titolo","url","frase","parola","testo_pubblicato","testo_link","categoria","browser"];
const categorie={"sport":"Sport","film-tv":"Film e Serie TV","":"Da classificare (non pubblicato)"};
function msg(t,ok=false){$("messaggio").textContent=t;$("messaggio").classList.toggle("ok",ok)}
async function richiesta(url,body){
 const opts=body===undefined?{cache:"no-store"}:{method:"POST",headers:{"Content-Type":"application/json","X-Link-Token":TOKEN},body:JSON.stringify(body),cache:"no-store"};
 const r=await fetch(url,opts);if(r.status===401){location.href="/admin";throw Error("Sessione scaduta.")}const x=await r.json();if(!r.ok)throw Error(x.errore||"Errore del programma.");return x;
}
function bottone(t,azione,classe=""){const b=document.createElement("button");b.type="button";b.textContent=t;b.className=classe;b.onclick=azione;return b;}
function visualizza(){
 $("contatore").textContent=dati.siti.length+" / "+dati.massimo+" siti"+(dati.in_corso?" · Aggiornamento in corso":" · Controllo automatico")+" · Amministratore";
 $("aggiungi").disabled=dati.siti.length>=dati.massimo || occupato;
 $("aggiorna").disabled=!dati.siti.length || dati.in_corso || occupato;
 const lista=$("lista");lista.replaceChildren();
 if(!dati.siti.length){const e=document.createElement("div");e.className="empty";const b=document.createElement("strong");b.textContent="Nessun sito configurato";e.append(b,"Clicca su Aggiungi sito per iniziare.");lista.append(e);return}
 for(const s of dati.siti){
  const card=document.createElement("article");card.className="card";
  const info=document.createElement("div");info.className="info";
  const titolo=document.createElement("h3");titolo.textContent=s.titolo;info.append(titolo);
  const cat=document.createElement("span");cat.className="tag-cat";cat.textContent=categorie[s.categoria]||categorie[""];info.append(cat);
  const p=document.createElement("p");p.className="frase";
  const v=s.visualizzazione;
  p.append(document.createTextNode(v.prima));
  const a=document.createElement("a");a.textContent=v.cliccabile;
  a.target="_blank";a.rel="noopener noreferrer";
  if(s.stato==="ok" && /^https?:\/\//i.test(s.link||""))a.href=s.link;
  p.append(a,document.createTextNode(v.dopo));
  info.append(p);
  const meta=document.createElement("div");meta.className="meta "+s.stato;
  if(s.stato==="ok"){meta.textContent="Collegamento trovato · "+new Date(s.controllato).toLocaleString("it-IT")}
  else if(s.stato==="errore"){meta.textContent="Non disponibile · "+(s.messaggio||"Errore")}
  else{meta.textContent="In attesa del primo controllo"}
  info.append(meta);
  const edit=document.createElement("div");edit.className="edit";
  edit.append(bottone("Modifica",()=>apri(s)),bottone("Elimina",()=>elimina(s),"danger"));
  card.append(info,edit);lista.append(card);
 }
}
async function carica(silenzioso=false){if(occupato)return;try{const x=await richiesta("/api/siti");if(!occupato){dati=x;visualizza()}}catch(e){if(!silenzioso)msg(e.message)}}
function apri(s=null){
 modificaId=s?s.id:null;$("editor-titolo").textContent=s?"Modifica sito":"Aggiungi sito";
 const f=$("modulo");f.reset();for(const k of campi){if(k==="browser")f.elements[k].checked=!!(s&&s[k]);else f.elements[k].value=s?s[k]||"":""}
 $("editor").hidden=false;f.elements.titolo.focus();$("editor").scrollIntoView({block:"nearest"});msg("");
}
function chiudi(){$("editor").hidden=true;modificaId=null;$("modulo").reset()}
async function salva(lista){
 occupato=true;$("salva").disabled=true;
 try{dati=await richiesta("/api/siti",{siti:lista,versione:dati.versione});chiudi();msg("Elenco salvato. Controllo automatico avviato.",true);return true;}
 catch(e){msg(e.message);return false;}finally{occupato=false;$("salva").disabled=false;visualizza()}
}
$("modulo").onsubmit=async e=>{
 e.preventDefault();if(occupato)return;
 const s={};for(const k of campi)s[k]=k==="browser"?e.target.elements[k].checked:e.target.elements[k].value;
 const lista=dati.siti.slice();
 if(modificaId){const i=lista.findIndex(x=>x.id===modificaId);if(i<0){msg("Questo sito è stato eliminato. Ricarica la pagina.");return}lista[i]=s;}
 else{if(lista.length>=dati.massimo){msg("Hai raggiunto il limite di siti.");return}lista.push(s)}
 await salva(lista);
};
async function elimina(s){if(occupato||!confirm("Eliminare "+s.titolo+"?"))return;await salva(dati.siti.filter(x=>x.id!==s.id));}
$("aggiungi").onclick=()=>apri();$("annulla").onclick=chiudi;
$("aggiorna").onclick=async()=>{try{dati=await richiesta("/api/aggiorna",{});msg("Aggiornamento richiesto.",true);visualizza()}catch(e){msg(e.message)}};
$("importa").onclick=()=>$("filecsv").click();
$("esporta").onclick=()=>{window.location.href="/api/esporta"};
$("filecsv").onchange=async e=>{
 const file=e.target.files[0];e.target.value="";
 if(!file || occupato)return;
 if(file.size>1024*1024){msg("File CSV troppo grande.");return;}
 if(dati.siti.length && !confirm("Importare il CSV sostituendo l’elenco attuale? Esporta prima una copia se vuoi conservarlo."))return;
 occupato=true;
 try{dati=await richiesta("/api/importa",{csv:await file.text(),versione:dati.versione});chiudi();msg("Siti importati e salvati.",true);}
 catch(err){msg(err.message)}finally{occupato=false;visualizza()}
};
let accessiAperti=false,accessiBusy=false,versioneAccessi=0;
function statoAccessi(t,errore=false){const n=$("msg-accessi");n.textContent=t;n.style.color=errore?"#a72b2b":"#197449"}
function dataAccessi(d){const t=new Date(d);return Number.isNaN(t.getTime())?d:t.toLocaleString("it-IT")}
function divAccessi(classe,testo){const n=document.createElement("div");n.className=classe;if(testo!==undefined)n.textContent=testo;return n}
async function copiaPassword(codice){try{await navigator.clipboard.writeText(codice);statoAccessi("Password copiata.")}catch(e){window.prompt("Copia questa password:",codice)}}
function mostraAccessi(x){
 $("conta-password").textContent=x.password.length;$("conta-utenti").textContent=x.utenti.length;
 const p=$("lista-password"),u=$("lista-dispositivi");p.replaceChildren();u.replaceChildren();
 if(!x.password.length)p.append(divAccessi("accessi-empty","Nessuna password disponibile."));
 if(!x.utenti.length)u.append(divAccessi("accessi-empty","Nessun dispositivo autorizzato."));
 for(const a of x.password){const row=divAccessi("accessi-row"),info=divAccessi("accessi-info"),pw=divAccessi("codice-invito",a.password);info.append(pw,divAccessi("sub",dataAccessi(a.creato)));const az=divAccessi("edit");az.append(bottone("Copia",()=>copiaPassword(a.password)),bottone("Elimina",()=>{if(confirm("Eliminare questa password? Non potrà più essere utilizzata."))modificaAccessi("/api/admin/password/elimina",{password:a.password},"Password eliminata.")},"danger"));row.append(info,az);p.append(row)}
 for(const a of x.utenti){const row=divAccessi("accessi-row"),info=divAccessi("accessi-info");info.append(divAccessi("nome-device",a.nome),divAccessi("sub","Autorizzato il "+dataAccessi(a.creato)));const az=divAccessi("edit");az.append(bottone("Revoca accesso",()=>{if(confirm("Revocare l'accesso a "+a.nome+" su questo dispositivo?"))modificaAccessi("/api/admin/dispositivo/revoca",{id:a.id},"Accesso revocato.")},"danger"));row.append(info,az);u.append(row)}
}
async function caricaAccessi(){if(!accessiAperti||accessiBusy)return;const v=++versioneAccessi;try{const x=await richiesta("/api/admin/accessi");if(v===versioneAccessi&&accessiAperti&&!accessiBusy)mostraAccessi(x)}catch(e){if(v===versioneAccessi&&accessiAperti)statoAccessi(e.message,true)}}
async function modificaAccessi(path,body,messaggio){if(accessiBusy)return;accessiBusy=true;++versioneAccessi;$("genera-password").disabled=true;try{const x=await richiesta(path,body);statoAccessi(x.nuova?"Password generata: "+x.nuova.password:messaggio);mostraAccessi(x)}catch(e){statoAccessi(e.message,true)}finally{accessiBusy=false;$("genera-password").disabled=false;caricaAccessi()}}
$("utenti-password").onclick=()=>{accessiAperti=!accessiAperti;$("pannello-accessi").hidden=!accessiAperti;$("utenti-password").setAttribute("aria-expanded",String(accessiAperti));if(accessiAperti){caricaAccessi();$("pannello-accessi").scrollIntoView({block:"nearest",behavior:"smooth"})}};
$("genera-password").onclick=()=>modificaAccessi("/api/admin/password/genera",{},"Password generata.");
setInterval(caricaAccessi,12000);
$("logout-admin").onclick=async()=>{try{await richiesta("/api/admin/logout",{});location.href="/"}catch(e){msg(e.message)}};
carica();setInterval(()=>carica(true),5000);
</script></body></html>"""



# ----- Immagine originale generata per le categorie, incorporata nel codice -----
# Un unico file Python: nessun asset da caricare separatamente.
IMMAGINE_CATEGORIE = base64.b64decode(
    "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"
)

STILE_PUBBLICO = r"""
:root{color-scheme:dark;--bg:#090b10;--surface:#161a22;--line:#ffffff1a;--white:#f7f8fb;--mute:#a9afbc;--accent:#c6e4ff;--green:#80e7ba}
*{box-sizing:border-box}html{scroll-behavior:smooth}body{margin:0;color:var(--white);font:15px/1.6 -apple-system,BlinkMacSystemFont,"Segoe UI",system-ui,sans-serif;background:radial-gradient(ellipse at 12% 0%,#1b2c33 0%,transparent 42%),radial-gradient(ellipse at 90% 15%,#261821 0%,transparent 38%),var(--bg);min-height:100vh;min-height:100dvh}
a{color:inherit;text-decoration:none}a,button,input{font:inherit}button{cursor:pointer}button:disabled{opacity:.55;cursor:default}a:focus-visible,button:focus-visible,input:focus-visible{outline:2px solid #d5f4ff;outline-offset:5px}
.top{max-width:1450px;margin:auto;padding:26px 48px;display:flex;align-items:center;justify-content:space-between;gap:14px}.brand{display:inline-flex;align-items:center;gap:10px;font-size:23px;font-weight:780;letter-spacing:-.9px;white-space:nowrap;line-height:1}.brand-mark{width:37px;height:37px;display:grid;place-items:center;border:1px solid #ffffff3b;border-radius:12px;background:linear-gradient(145deg,#305659,#192128);box-shadow:0 6px 20px #0005;font-size:17px;font-weight:800;color:#d9ffec}.brand-mark::after{content:"▶";font-size:15px;margin-left:2px}.brand em{font-style:normal;color:#a7e8d2}.admin-link{display:inline-flex;gap:7px;align-items:center;border:1px solid #ffffff1a;border-radius:999px;padding:7px 12px;color:#aeb6c5;font-size:12px;line-height:1.35;white-space:nowrap;transition:background .2s,color .2s}.admin-link:hover{background:#ffffff12;color:white}.admin-link .lock{width:11px;height:9px;border:1px solid currentColor;border-radius:2px;position:relative;margin-top:3px}.admin-link .lock:before{content:"";position:absolute;left:2px;right:2px;height:5px;border:1px solid currentColor;border-bottom:0;border-radius:4px 4px 0 0;bottom:7px}
.shell{max-width:1280px;margin:auto;padding:45px 48px 80px}.heading{margin-bottom:31px}h1{font-size:clamp(35px,5vw,64px);letter-spacing:-.065em;line-height:1.06;font-weight:760;margin:0 0 10px}.muted{color:var(--mute)}.heading p{font-size:clamp(15px,1.7vw,18px);margin:0;color:#a9b5c3}
.category-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:22px}.category-card{--theme:#a0f4c8;position:relative;display:flex;align-items:flex-end;min-height:clamp(350px,38vw,505px);overflow:hidden;border-radius:22px;border:1px solid #ffffff2a;isolation:isolate;box-shadow:0 26px 65px #0006;transition:transform .28s,border-color .28s,box-shadow .28s;background:#101b1b}.category-card.film-tv{--theme:#ffc3a0;background:#31171b}.category-card::before{content:"";position:absolute;z-index:-2;inset:0;background-image:url('/assets/categorie-v3.webp');background-repeat:no-repeat;background-size:200% auto;background-position:left center;transition:transform .45s cubic-bezier(.2,.6,.3,1)}.category-card.film-tv::before{background-position:right center}.category-card::after{content:"";position:absolute;inset:0;z-index:-1;background:linear-gradient(180deg,#00000008 0%,#00000000 35%,#00000050 61%,#030607d9 95%),linear-gradient(90deg,#00000025,transparent)}.category-card:hover{transform:translateY(-5px);border-color:#ffffff75;box-shadow:0 30px 80px #000a}.category-card:hover::before{transform:scale(1.035)}.category-content{position:relative;width:100%;display:flex;align-items:flex-end;justify-content:space-between;gap:18px;padding:30px 30px 32px}.category-content h2{font-size:clamp(29px,3.8vw,48px);font-weight:770;letter-spacing:-.055em;line-height:1.04;margin:0 0 10px}.category-content p{color:#e1e4eb;font-size:15px;margin:0}.circle-arrow{display:grid;place-items:center;width:53px;height:53px;flex-shrink:0;border-radius:50%;border:1px solid #ffffff68;background:#ffffff1d;backdrop-filter:blur(10px);color:white;font-size:27px;font-weight:400;line-height:1;transition:background .2s,color .2s}.category-card:hover .circle-arrow{background:var(--theme);color:#141819;border-color:var(--theme)}
.footer{margin:22px auto 0;color:#89929e;font-size:12px;text-align:center}.ever{display:inline-block;width:6px;height:6px;border-radius:50%;background:#83e5ba;margin-right:6px;vertical-align:1px}
.back{display:inline-flex;align-items:center;color:#cad3df;font-size:14px;gap:8px;margin-bottom:24px}.back:hover{color:white}.category-hero{position:relative;overflow:hidden;border:1px solid #ffffff1c;border-radius:22px;min-height:185px;display:flex;align-items:flex-end;padding:28px 30px;margin-bottom:28px;background:#172920;isolation:isolate}.category-hero.film-tv{background:#2c171a}.category-hero:before{content:"";position:absolute;z-index:-2;inset:0;background-image:url('/assets/categorie-v3.webp');background-size:200% auto;background-position:left 45%;background-repeat:no-repeat}.category-hero.film-tv:before{background-position:right 45%}.category-hero:after{content:"";position:absolute;inset:0;z-index:-1;background:linear-gradient(90deg,#070b0de6,#070b0d48 75%),linear-gradient(0deg,#070b0dac,transparent)}.category-hero h1{font-size:clamp(33px,5vw,53px);margin:0;overflow-wrap:anywhere}.section-head{display:flex;align-items:baseline;justify-content:space-between;gap:15px;margin-bottom:15px;flex-wrap:wrap}.section-head h2{margin:0;font-size:23px;letter-spacing:-.035em}.status{font-size:13px;color:var(--mute);margin:0 0 13px}.status:empty{display:none}
.gridcards{display:grid;grid-template-columns:repeat(auto-fill,minmax(min(100%,255px),1fr));gap:16px}.link-card{display:flex;flex-direction:column;gap:14px;min-width:0;background:linear-gradient(145deg,#1d262c,#13171f);border:1px solid #ffffff1a;border-radius:18px;padding:22px;transition:border-color .2s,transform .2s}.link-card.film-tv{background:linear-gradient(145deg,#2c2029,#15171e)}.link-card:hover{transform:translateY(-2px);border-color:#ffffff38}.card-top{display:flex;align-items:center;justify-content:space-between;gap:10px}.site-icon{width:43px;height:43px;border-radius:13px;background:#a5eac41b;border:1px solid #a5eac42f;color:#a5eac4;display:grid;place-items:center;font-size:22px;font-weight:600}.film-tv .site-icon{color:#ffc1a8;background:#ffc1a818;border-color:#ffc1a82b}.card-state{font-size:12px;color:var(--mute)}.card-state.ready{color:var(--green)}.card-state.ready:before{content:"";display:inline-block;width:6px;height:6px;background:currentColor;border-radius:50%;margin-right:5px;vertical-align:2px}.link-card h3{margin:0;font-size:21px;letter-spacing:-.025em;line-height:1.2;overflow-wrap:anywhere}.link-card p{margin:0;color:#bac2ce;font-size:14px;overflow-wrap:anywhere}.go{color:#defdf1;font-weight:650;text-decoration:underline;text-underline-offset:3px}.open-button{margin-top:auto;display:flex;align-items:center;justify-content:space-between;gap:15px;padding:12px 15px;border-radius:11px;background:#eef5f3;color:#132321;font-weight:720;overflow-wrap:anywhere;line-height:1.3}.open-button:hover{background:#b4efda}.film-tv .open-button{background:#fff0eb;color:#32211c}.film-tv .open-button:hover{background:#ffd3c3}.open-button span:last-child{flex-shrink:0;font-size:19px}.empty{padding:42px 25px;border:1px dashed #ffffff24;background:#14181e;border-radius:16px;text-align:center;color:#b1bac8}.empty strong{display:block;color:white;font-size:19px;margin-bottom:6px}
.login-shell{max-width:470px;margin:7vh auto;padding:24px}.login-card{background:#1a2028eb;border:1px solid #ffffff20;border-radius:24px;padding:30px;box-shadow:0 24px 70px #0007}.login-card h1{font-size:35px;letter-spacing:-.045em}.login-card p{color:var(--mute)}.login-card label{display:block;font-size:13px;font-weight:620;margin:17px 0}.login-card input{display:block;padding:13px 15px;border:1px solid #ffffff25;background:#0d1016;color:white;border-radius:11px;width:100%;margin-top:5px}.primary{width:100%;border:0;border-radius:11px;padding:12px;background:#e6f4f0;color:#182a26;font-weight:750}.primary:hover{background:#b7ebd8}.message{min-height:20px;margin-top:12px;color:#ffc1c1;font-size:13px}
@media(max-width:850px){.top{padding:22px 27px}.shell{padding:33px 27px 60px}.category-card{min-height:365px}.category-content{padding:24px;gap:10px}.category-content h2{font-size:35px}.category-content p{font-size:13px}.circle-arrow{width:44px;height:44px;font-size:22px}}
@media(max-width:610px){.top{padding:18px 19px}.brand{font-size:20px;gap:8px}.brand-mark{width:32px;height:32px;border-radius:10px}.shell{padding:28px 18px 46px}.heading{margin-bottom:23px}.category-grid{grid-template-columns:1fr;gap:15px}.category-card{min-height:282px;border-radius:19px}.category-content{padding:20px 21px}.category-content h2{font-size:32px}.category-hero{min-height:160px;padding:22px}.gridcards{gap:12px}.link-card{padding:18px}.admin-link{font-size:11px;padding:7px 10px}.login-shell{margin:3vh auto;padding:18px}.login-card{padding:25px}}

.entry-page{position:relative;isolation:isolate}.entry-page:before{content:"";position:fixed;inset:0;z-index:-1;background:linear-gradient(180deg,#090b10ba,#090b10f2),url('/assets/categorie-v3.webp') center center/cover no-repeat;opacity:.72}.entry-card{background:#161b24eb;border-color:#ffffff26;backdrop-filter:blur(18px);box-shadow:0 28px 90px #0008}.entry-card h1{font-size:40px}.entry-card .invite-help{display:block;color:#aab4c3;font-size:12px;font-weight:400;margin:7px 0 0}.entry-card input::placeholder{color:#697383}.entry-card .primary{margin-top:5px}
@media(prefers-reduced-motion:reduce){*{scroll-behavior:auto!important;transition:none!important}}
"""

INTESTAZIONE = r'''<header class="top"><a class="brand" href="/" aria-label="AllFreeSites, pagina iniziale"><span class="brand-mark" aria-hidden="true"></span><span>AllFree<em>Sites</em></span></a><a href="/admin" class="admin-link"><span class="lock" aria-hidden="true"></span>Admin</a></header>'''

PAGINA_HOME = r"""<!doctype html><html lang="it"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><meta name="theme-color" content="#090b10"><title>AllFreeSites</title><style>__STYLE__</style></head>
<body>__HEADER__<main class="shell"><div class="heading"><h1>Cosa vuoi guardare?</h1><p>Scegli una categoria.</p></div>
<nav class="category-grid" aria-label="Categorie">
<a class="category-card sport" href="/categoria/sport"><div class="category-content"><div><h2>Sport</h2><p>Partite, competizioni e sport.</p></div><span class="circle-arrow" aria-hidden="true">↗</span></div></a>
<a class="category-card film-tv" href="/categoria/film-tv"><div class="category-content"><div><h2>Film e Serie TV</h2><p>Cinema, serie e intrattenimento.</p></div><span class="circle-arrow" aria-hidden="true">↗</span></div></a>
</nav><footer class="footer"><span class="ever"></span>Collegamenti aggiornati automaticamente</footer></main></body></html>"""

PAGINA_LOGIN = r"""<!doctype html><html lang="it"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>AllFreeSites · Admin</title><style>__STYLE__</style></head>
<body>__HEADER__<main class="login-shell"><section class="login-card"><a class="back" href="/">← Torna alla home</a><h1>Accesso admin</h1><p>Entra nel pannello di gestione.</p>
<form id="modulo"><label>Nome utente<input id="username" name="username" autocomplete="username" required maxlength="80" autocapitalize="off" spellcheck="false"></label>
<label>Password<input id="password" name="password" type="password" autocomplete="current-password" required maxlength="512"></label><button id="invia" class="primary" type="submit">Accedi</button></form><div id="messaggio" class="message" role="status" aria-live="polite"></div></section></main>
<script>
const TOKEN="__AUTH_TOKEN__",$=id=>document.getElementById(id);
$("modulo").onsubmit=async e=>{e.preventDefault();$("invia").disabled=true;$("messaggio").textContent="";try{const r=await fetch("/auth/admin",{method:"POST",headers:{"Content-Type":"application/json","X-Auth-Token":TOKEN},body:JSON.stringify({username:$("username").value,password:$("password").value})});const x=await r.json();if(!r.ok)throw Error(x.errore||"Impossibile accedere.");location.replace("/admin")}catch(err){$("messaggio").textContent=err.message}finally{$("invia").disabled=false}};
</script></body></html>"""

PAGINA_ACCESSO = r"""<!doctype html><html lang="it"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><meta name="theme-color" content="#090b10"><title>AllFreeSites · Accedi</title><style>__STYLE__</style></head>
<body class="entry-page">__HEADER__<main class="login-shell"><section class="login-card entry-card"><h1>Accedi</h1><p>Inserisci i dati per entrare.</p>
<form id="modulo"><label>Nome utente<input id="username" name="username" autocomplete="username" required maxlength="60" placeholder="Il tuo nome" autocapitalize="words"></label>
<label>Password<input id="password" name="password" type="password" autocomplete="one-time-code" required minlength="8" maxlength="8" placeholder="8 caratteri" autocapitalize="characters" spellcheck="false" aria-describedby="aiuto-password"><span id="aiuto-password" class="invite-help">Chiedi la password ad un admin</span></label>
<button id="invia" class="primary" type="submit">Accedi</button></form><div id="messaggio" class="message" role="status" aria-live="polite"></div></section></main>
<script>
const TOKEN="__AUTH_TOKEN__",$=id=>document.getElementById(id);
$("modulo").onsubmit=async e=>{e.preventDefault();$("invia").disabled=true;$("messaggio").textContent="";$("invia").textContent="Accesso in corso…";try{const r=await fetch("/auth/invito",{method:"POST",headers:{"Content-Type":"application/json","X-Auth-Token":TOKEN},body:JSON.stringify({username:$("username").value,password:$("password").value})});const x=await r.json();if(!r.ok)throw Error(x.errore||"Impossibile accedere.");location.replace("/")}catch(err){$("messaggio").textContent=err.message}finally{$("invia").disabled=false;$("invia").textContent="Accedi"}};
</script></body></html>"""


PAGINA_CATEGORIA = r"""<!doctype html><html lang="it"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><meta name="theme-color" content="#090b10"><title>AllFreeSites · __NOME__</title><style>__STYLE__</style></head>
<body>__HEADER__<main class="shell"><a href="/" class="back">← Tutte le categorie</a><div class="category-hero __CAT__"><h1>__NOME__</h1></div><div class="section-head"><h2>Siti disponibili</h2><span id="conta" class="muted"></span></div><p id="status" class="status" role="status" aria-live="polite">Caricamento…</p><div id="catalogo" class="gridcards"></div><noscript><p>Attiva JavaScript per visualizzare i collegamenti aggiornati.</p></noscript></main>
<script>
const CAT="__CAT__", AUTO=__AUTO__,$=id=>document.getElementById(id);let busy=false,previous=null,autorizzaRedirect=AUTO;
function el(tag,classe,testo){const n=document.createElement(tag);if(classe)n.className=classe;if(testo!==undefined)n.textContent=testo;return n}
function urlValido(s){if(typeof s!=="string"||!s)return false;try{const u=new URL(s);return (u.protocol==="https:"||u.protocol==="http:")&&!u.username&&!u.password}catch(e){return false}}
function link(a,url){if(urlValido(url)){a.href=url;a.rel="noreferrer noopener";return true}return false}
function card(s){const c=el("article","link-card "+CAT),top=el("div","card-top"),ic=el("div","site-icon",CAT==="sport"?"↗":"▶");ic.setAttribute("aria-hidden","true");const ready=urlValido(s.link);top.append(ic,el("span","card-state "+(ready?"ready":""),ready?"Disponibile":s.stato==="errore"?"Non disponibile":"In aggiornamento"));c.append(top,el("h3","",s.titolo));
 const v=s.visualizzazione;if(v.prima||v.dopo){const p=el("p","");p.append(document.createTextNode(v.prima));const a=el("a","go",v.cliccabile);link(a,s.link);p.append(a,document.createTextNode(v.dopo));c.append(p)}
 if(ready){const a=el("a","open-button");a.append(el("span","",(!v.prima&&!v.dopo)?(v.cliccabile||"Apri sito"):"Apri sito"),el("span","","↗"));link(a,s.link);c.append(a)}else if(!v.prima&&!v.dopo)c.append(el("p","",v.cliccabile));return c}
function render(siti){const root=$("catalogo");root.replaceChildren();$("conta").textContent=siti.length+(siti.length===1?" sito":" siti");if(!siti.length){const empty=el("div","empty");empty.style.gridColumn="1 / -1";empty.append(el("strong","","Nessun sito ancora pubblicato"),el("span","","Torna più tardi."));root.append(empty);return}for(const s of siti)root.append(card(s))}
async function carica(){if(busy)return;busy=true;try{const r=await fetch("/api/catalogo",{cache:"no-store"});if(r.status===401){location.replace("/");return}if(!r.ok)throw Error();const x=await r.json(),g=x.categorie.find(c=>c.id===CAT);if(!g)throw Error();const siti=g.siti;if(autorizzaRedirect&&siti.length!==1)autorizzaRedirect=false;if(autorizzaRedirect&&siti.length===1&&urlValido(siti[0].link)){location.replace(siti[0].link);return}const key=JSON.stringify(siti);if(key!==previous){render(siti);previous=key}$("status").textContent=autorizzaRedirect&&siti.length===1&&siti[0].stato==="attesa"?"Recupero del collegamento in corso. Si aprirà appena pronto.":"";}catch(e){$("status").textContent="Impossibile aggiornare il catalogo. Riprovo tra poco."}finally{busy=false}}
let cicli=0;async function prossimo(){await carica();cicli++;setTimeout(prossimo,AUTO&&cicli<12?2500:15000)}prossimo();
</script></body></html>"""


def pagina_pubblica(template, admin=False):
    html=template.replace("__STYLE__",STILE_PUBBLICO).replace("__HEADER__",INTESTAZIONE)
    return html.replace("__AUTH_TOKEN__",AUTH_TOKEN) if admin else html


def risorsa_immagine(start_response):
    dati=IMMAGINE_CATEGORIE
    start_response("200 OK",[("Content-Type","image/webp"),("Content-Length",str(len(dati))),("Cache-Control","public, max-age=86400"),("X-Content-Type-Options","nosniff")])
    return [dati]


def reindirizza(start_response, url, extra=None):
    # URL esterni approvati dall'admin e recuperati dallo scraper; niente destinazioni da parametri utente.
    loc=quote(url,safe=":/?#[]@!$&'()*+,;=%")
    start_response("302 Found",[("Location",loc),("Content-Length","0"),("Cache-Control","no-store"),("Referrer-Policy","no-referrer"),("X-Content-Type-Options","nosniff")]+(extra or []))
    return [b""]


def risposta(start_response, codice, contenuto, tipo="application/json", extra=None):
    if tipo == "application/json":
        contenuto = json.dumps(contenuto, ensure_ascii=False)
    dati = contenuto.encode("utf-8")
    status = {200:"200 OK", 400:"400 Bad Request", 401:"401 Unauthorized",
              403:"403 Forbidden", 404:"404 Not Found", 405:"405 Method Not Allowed",
              429:"429 Too Many Requests", 503:"503 Service Unavailable"}[codice]
    headers = [
        ("Content-Type", tipo+"; charset=utf-8"), ("Content-Length", str(len(dati))),
        ("Cache-Control", "no-store"), ("X-Content-Type-Options", "nosniff"),
        ("X-Frame-Options", "DENY"), ("Referrer-Policy", "no-referrer"),
        ("Content-Security-Policy", "default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; connect-src 'self'; frame-ancestors 'none'; base-uri 'none'; form-action 'self'"),
    ]
    if extra: headers.extend(extra)
    start_response(status, headers)
    return [dati]


def leggi_json(environ, limite=1024*1024):
    if environ.get("CONTENT_TYPE", "").split(";")[0].strip().lower() != "application/json":
        raise ValueError("Formato della richiesta non valido.")
    n=int(environ.get("CONTENT_LENGTH") or "0")
    if not 0<n<=limite:
        raise ValueError("Richiesta troppo grande o vuota.")
    dati=json.loads(environ["wsgi.input"].read(n))
    if not isinstance(dati,dict):
        raise ValueError("Richiesta non valida.")
    return dati


def application(environ, start_response):
    metodo=environ.get("REQUEST_METHOD","GET")
    percorso=environ.get("PATH_INFO","/")
    if metodo=="GET" and percorso=="/assets/categorie-v3.webp":
        return risorsa_immagine(start_response)
    home=("/","/index.html","/utenti","/utenti/","/catalogo","/catalogo/")
    try:
        if metodo=="GET" and percorso in home:
            avvia_in_background()
            autorizzato,extra=accesso_catalogo(environ)
            if autorizzato:
                return risposta(start_response,200,pagina_pubblica(PAGINA_HOME),"text/html",extra)
            return risposta(start_response,200,pagina_pubblica(PAGINA_ACCESSO,True),"text/html")
        inizializza()
    except Exception as e:
        print("Impossibile inizializzare il servizio:",str(e),flush=True)
        return risposta(start_response,503,"Il servizio non è ancora configurato o il database non risponde.","text/plain")
    if percorso=="/healthz" and metodo=="GET":
        return risposta(start_response,200,"OK","text/plain")
    try:
        if metodo=="GET":
            if percorso in ("/admin","/admin/"):
                html=PAGINA_ADMIN.replace("__TOKEN__",TOKEN) if sessione(environ,"admin") else pagina_pubblica(PAGINA_LOGIN,True)
                return risposta(start_response,200,html,"text/html")
            # Autorizzazione sul server, non soltanto un controllo grafico.
            if percorso.startswith("/categoria/") or percorso=="/api/catalogo":
                autorizzato,extra=accesso_catalogo(environ)
                if not autorizzato:
                    if percorso=="/api/catalogo":
                        return risposta(start_response,401,{"errore":"Accesso richiesto."})
                    return reindirizza(start_response,"/")
                if percorso=="/api/catalogo":
                    return risposta(start_response,200,catalogo())
                cat=percorso[len("/categoria/"):].rstrip("/")
                if cat not in CATEGORIE:
                    return risposta(start_response,404,{"errore":"Categoria non trovata."})
                gruppo=next(g for g in catalogo()["categorie"] if g["id"]==cat)
                lista=gruppo["siti"]
                if len(lista)==1 and lista[0]["link"] and indirizzo_web(lista[0]["link"]):
                    return reindirizza(start_response,lista[0]["link"],extra)
                html=pagina_pubblica(PAGINA_CATEGORIA).replace("__CAT__",cat).replace("__NOME__",CATEGORIE[cat]).replace("__AUTO__","true" if len(lista)==1 else "false")
                return risposta(start_response,200,html,"text/html",extra)
            if percorso in ("/api/siti","/api/esporta","/api/admin/accessi"):
                if not sessione(environ,"admin"):
                    return risposta(start_response,401,{"errore":"Accesso amministratore richiesto."})
                if percorso=="/api/siti":
                    return risposta(start_response,200,stato_completo())
                if percorso=="/api/admin/accessi":
                    return risposta(start_response,200,elenco_accessi())
                with lock:
                    testo=esporta_csv(siti)
                return risposta(start_response,200,testo,"text/csv",[("Content-Disposition",'attachment; filename="siti.csv"')])
            return risposta(start_response,404,{"errore":"Pagina non trovata."})
        if metodo!="POST":
            return risposta(start_response,405,{"errore":"Metodo non consentito."})
        if percorso=="/auth/admin":
            if not confronta(environ.get("HTTP_X_AUTH_TOKEN",""),AUTH_TOKEN):
                return risposta(start_response,403,{"errore":"Ricarica la pagina e riprova."})
            dati=leggi_json(environ,8192)
            raw=dati.get("username","")
            account=raw.casefold()[:80] if isinstance(raw,str) else ""
            if not limita(environ,"login",account):
                return risposta(start_response,429,{"errore":"Troppi tentativi. Riprova tra qualche minuto."})
            admin,pwd,_,_=variabili()
            if not isinstance(dati.get("password"),str) or not (isinstance(raw,str) and confronta(raw.strip(),admin) and confronta(dati["password"],pwd)):
                return risposta(start_response,401,{"errore":"Nome utente o password non validi."})
            cookie,ttl=crea_sessione("admin",admin)
            return risposta(start_response,200,{"ok":True},extra=[header_cookie("admin",cookie,ttl)])
        if percorso=="/auth/invito":
            if not confronta(environ.get("HTTP_X_AUTH_TOKEN",""),AUTH_TOKEN):
                return risposta(start_response,403,{"errore":"Ricarica la pagina e riprova."})
            dati=leggi_json(environ,8192)
            raw=dati.get("username","")
            if not limita(environ,"invito",raw.strip().casefold()[:60] if isinstance(raw,str) else ""):
                return risposta(start_response,429,{"errore":"Troppi tentativi. Riprova tra qualche minuto."})
            # Non consumare altri inviti se il browser è già autorizzato.
            autorizzato,extra=accesso_catalogo(environ)
            if autorizzato:
                return risposta(start_response,200,{"ok":True},extra=extra)
            token=riscatta_invito(raw,dati.get("password",""))
            if token is None:
                return risposta(start_response,401,{"errore":"Password non valida, già utilizzata o eliminata. Chiedi una nuova password ad un admin."})
            return risposta(start_response,200,{"ok":True},extra=[cookie_dispositivo(token,TTL_DISPOSITIVO)])
        azioni=("/api/siti","/api/importa","/api/aggiorna","/api/admin/logout","/api/admin/password/genera","/api/admin/password/elimina","/api/admin/dispositivo/revoca")
        if percorso not in azioni:
            return risposta(start_response,404,{"errore":"Pagina non trovata."})
        if not sessione(environ,"admin"):
            return risposta(start_response,401,{"errore":"Accesso amministratore richiesto."})
        if not confronta(environ.get("HTTP_X_LINK_TOKEN",""),TOKEN):
            return risposta(start_response,403,{"errore":"Sessione scaduta. Ricarica la pagina e riprova."})
        dati=leggi_json(environ)
        if percorso=="/api/siti":
            return risposta(start_response,200,cambia_siti(dati.get("siti"),dati.get("versione")))
        if percorso=="/api/importa":
            return risposta(start_response,200,cambia_siti(leggi_csv_testo(dati.get("csv")),dati.get("versione")))
        if percorso=="/api/aggiorna":
            evento.set()
            return risposta(start_response,200,stato_completo())
        if percorso=="/api/admin/password/genera":
            nuova=nuovo_invito()
            return risposta(start_response,200,{**elenco_accessi(),"nuova":nuova})
        if percorso=="/api/admin/password/elimina":
            elimina_invito(dati.get("password"))
            return risposta(start_response,200,elenco_accessi())
        if percorso=="/api/admin/dispositivo/revoca":
            revoca_dispositivo(dati.get("id"))
            return risposta(start_response,200,elenco_accessi())
        return risposta(start_response,200,{"ok":True},extra=[header_cookie("admin")])
    except (ValueError,KeyError,TypeError,csv.Error) as e:
        return risposta(start_response,400,{"errore":str(e)})
    except OSError:
        return risposta(start_response,503,{"errore":"Database non disponibile. Riprova tra poco."})
