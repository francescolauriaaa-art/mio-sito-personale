# -*- coding: utf-8 -*-
"""Pannello privato online — Render + Upstash.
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
from urllib.parse import urljoin, urlsplit
from urllib.request import Request, build_opener, HTTPRedirectHandler

MAX_SITI = 50
INTERVALLO_SECONDI = 300
LIMITE_BYTES = 12 * 1024 * 1024
CHIAVE_DB = "link-automatici-v1:config"
CHIAVE_UTENTI = "link-automatici-v1:accounts"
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

# ----- Account, approvazioni e sessioni -----
users_lock = threading.RLock()
utenti = {}
MAX_UTENTI = 500
ITERAZIONI = 600000
TTL_ADMIN = 8 * 3600
TTL_USER = 7 * 86400
rate_lock = threading.Lock()
rate_buckets = {}


def leggi_utenti():
    raw = redis("GET", CHIAVE_UTENTI)
    if raw is None:
        return {}
    dati = json.loads(raw)
    if not isinstance(dati, dict):
        raise ValueError("Archivio utenti non valido.")
    return dati


def salva_utenti(nuovi):
    if redis("SET", CHIAVE_UTENTI, json.dumps(nuovi, ensure_ascii=False)) != "OK":
        raise OSError("Salvataggio account non riuscito.")


def inizializza():
    global pronto, siti, versione, risultati, utenti
    if pronto:
        return
    with init_lock:
        if pronto:
            return
        variabili()
        lista, rev = leggi_database()
        accounts = leggi_utenti()
        with lock:
            siti = lista
            versione = rev
            risultati = {s["id"]:attesa() for s in siti}
        with users_lock:
            utenti = accounts
        threading.Thread(target=aggiorna, daemon=True).start()
        pronto = True


def nome_utente(value):
    if not isinstance(value, str):
        raise ValueError("Nome utente non valido.")
    u = value.strip().casefold()
    if not re.fullmatch(r"[a-z0-9._-]{3,48}", u):
        raise ValueError("Il nome utente deve avere 3-48 caratteri: lettere, numeri, punto, trattino o underscore.")
    return u


def password_hash(password, salt):
    return hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), bytes.fromhex(salt), ITERAZIONI).hex()


def confronta(a, b):
    return hmac.compare_digest(str(a).encode("utf-8"), str(b).encode("utf-8"))


def limita(environ, azione, account=""):
    """Limiti di abuso a breve termine per un piccolo servizio privato."""
    adesso = time.monotonic()
    ip = (environ.get("HTTP_X_FORWARDED_FOR", "").split(",")[0].strip()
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


def registra_utente(dati):
    global utenti
    u=nome_utente(dati.get("username"))
    nome=dati.get("nome","")
    pwd=dati.get("password","")
    if not isinstance(nome,str) or not nome.strip() or len(nome)>80:
        raise ValueError("Inserisci il tuo nome (massimo 80 caratteri).")
    if not isinstance(pwd,str) or not 12<=len(pwd)<=128:
        raise ValueError("Scegli una password di 12-128 caratteri.")
    admin_user=variabili()[0].casefold()
    if u==admin_user:
        raise ValueError("Nome utente non disponibile.")
    with users_lock:
        if u in utenti or len(utenti)>=MAX_UTENTI:
            raise ValueError("Nome utente non disponibile oppure limite account raggiunto.")
    salt=secrets.token_hex(16)
    hashed=password_hash(pwd,salt)
    nuovo={"username":u,"nome":nome.strip(),"salt":salt,"hash":hashed,
           "stato":"pending","rev":1,"uid":secrets.token_hex(16),"creato":ora()}
    with users_lock:
        if u in utenti or len(utenti)>=MAX_UTENTI:
            raise ValueError("Nome utente non disponibile oppure limite account raggiunto.")
        copia={**utenti,u:nuovo}
        salva_utenti(copia)
        utenti=copia


def controlla_login_utente(dati):
    try:
        u=nome_utente(dati.get("username"))
    except ValueError:
        u=""
    password=dati.get("password","")
    if not isinstance(password,str) or not 1<=len(password)<=128:
        return None, "Credenziali non valide."
    with users_lock:
        record=dict(utenti[u]) if u in utenti else None
    salt=record["salt"] if record else "00000000000000000000000000000000"
    computed=password_hash(password,salt)
    if not record or not confronta(computed,record["hash"]):
        return None, "Credenziali non valide."
    if record["stato"]=="pending":
        return None, "La richiesta è in attesa di approvazione."
    if record["stato"]!="approved":
        return None, "Il tuo accesso non è attivo. Contatta l'amministratore."
    return record,None


def elenco_utenti():
    with users_lock:
        lista=[{k:u[k] for k in ("username","nome","stato","creato")} for u in utenti.values()]
    lista.sort(key=lambda u:(u["stato"]!="pending",u["nome"].casefold()))
    return {"utenti":lista,"pending":sum(u["stato"]=="pending" for u in lista)}


def modifica_utente(dati):
    global utenti
    username=nome_utente(dati.get("username"))
    azione=dati.get("azione")
    if azione not in {"approve","reject","revoke","delete"}:
        raise ValueError("Azione non valida.")
    with users_lock:
        if username not in utenti:
            raise ValueError("Utente non trovato.")
        copia=dict(utenti)
        if azione=="delete":
            del copia[username]
        else:
            record=dict(copia[username])
            record["stato"]={"approve":"approved","reject":"rejected","revoke":"revoked"}[azione]
            record["rev"]+=1  # Revoca immediatamente anche le sessioni già aperte.
            copia[username]=record
        salva_utenti(copia)
        utenti=copia
    return elenco_utenti()


def b64e(value):
    return base64.urlsafe_b64encode(value).decode("ascii").rstrip("=")


def b64d(value):
    return base64.urlsafe_b64decode(value+"="*((-len(value))%4))


def chiave_sessioni():
    user,pwd,_,token=variabili()
    return hmac.new(token.encode("utf-8"), ("allfreesites-session-v2:"+user+":"+pwd).encode("utf-8"), hashlib.sha256).digest()


def crea_sessione(role, username, rev=0, uid=""):
    ttl=TTL_ADMIN if role=="admin" else TTL_USER
    payload=b64e(json.dumps({"role":role,"u":username,"rev":rev,"uid":uid,"exp":int(time.time())+ttl,
                            "nonce":secrets.token_urlsafe(16)},separators=(",",":")).encode("utf-8"))
    firma=b64e(hmac.new(chiave_sessioni(),payload.encode("ascii"),hashlib.sha256).digest())
    return payload+"."+firma,ttl


def sessione(environ, role):
    cookie_name="afs_admin" if role=="admin" else "afs_user"
    try:
        jar=SimpleCookie()
        jar.load(environ.get("HTTP_COOKIE",""))
        s=jar[cookie_name].value
        if len(s)>2048:
            return None
        payload,firma=s.split(".",1)
        expected=b64e(hmac.new(chiave_sessioni(),payload.encode("ascii"),hashlib.sha256).digest())
        if not hmac.compare_digest(firma,expected):
            return None
        d=json.loads(b64d(payload))
        if d["role"]!=role or d["exp"]<=int(time.time()):
            return None
        if role=="admin":
            return d if confronta(d["u"],variabili()[0]) else None
        with users_lock:
            u=utenti.get(d["u"])
            if not u or u["stato"]!="approved" or u["rev"]!=d["rev"] or u.get("uid")!=d.get("uid"):
                return None
        return d
    except (ValueError,TypeError,KeyError,AttributeError,CookieError,UnicodeError):
        return None


def header_cookie(role, value="", ttl=0):
    name="afs_admin" if role=="admin" else "afs_user"
    return ("Set-Cookie",f"{name}={value}; Path=/; Max-Age={ttl}; Secure; HttpOnly; SameSite=Lax")


def catalogo():
    """Non restituisce mai URL della fonte, frase da cercare o dati amministrativi."""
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
                "disponibile":r["stato"]=="ok","controllato":r["controllato"]})
        return {"categorie":[{"id":k,"nome":CATEGORIE[k],"siti":gruppi[k]} for k in CATEGORIE]}


def nome_visitatore(session):
    with users_lock:
        return utenti.get(session["u"],{}).get("nome","")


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
</style></head>
<body><main>
<header>
<div><h1>I miei collegamenti</h1><p id="contatore" class="sub">Pannello amministratore · Caricamento…</p><a class="navlink" href="/utenti" target="_blank" rel="noopener">Area utenti</a></div>
<div class="actions"><button id="gestione-utenti" type="button">Gestisci utenti</button><button id="logout-admin" type="button">Esci</button><button id="importa" type="button">Importa CSV</button><button id="esporta" type="button">Esporta CSV</button><button id="aggiorna" type="button">Aggiorna tutti</button><button id="aggiungi" class="primary" type="button">+ Aggiungi sito</button></div>
</header>
<input id="filecsv" type="file" accept=".csv,text/csv" hidden>
<div id="messaggio" role="status" aria-live="polite"></div>
<section id="pannello-utenti" class="panel" hidden>
<h2>Richieste di accesso e utenti</h2>
<p class="sub">Approva chi può accedere al catalogo. Puoi revocare l'accesso in qualsiasi momento.</p>
<div id="lista-utenti"></div>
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
const categorie={"sport":"Sport","film-tv":"Film e Serie TV","":"Da classificare (nascosto agli utenti)"};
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
let aperturaUtenti=false;
function rigaUtente(u){
 const row=document.createElement("div");row.className="user-row";
 const desc=document.createElement("div");const nome=document.createElement("strong");nome.textContent=u.nome;
 const st=document.createElement("p");st.className="user-status";
 st.textContent="@"+u.username+" · "+({pending:"In attesa di approvazione",approved:"Approvato",revoked:"Accesso revocato",rejected:"Rifiutato"}[u.stato]||u.stato);
 desc.append(nome,st);
 const a=document.createElement("div");a.className="actions";
 if(u.stato!=="approved")a.append(bottone("Approva",()=>cambiaUtente(u,"approve"),"primary"));
 if(u.stato==="pending")a.append(bottone("Rifiuta",()=>cambiaUtente(u,"reject"),"danger"));
 if(u.stato==="approved")a.append(bottone("Revoca accesso",()=>cambiaUtente(u,"revoke"),"danger"));
 a.append(bottone("Elimina account",()=>cambiaUtente(u,"delete"),"danger"));
 row.append(desc,a);return row;
}
async function caricaUtenti(){
 try{const x=await richiesta("/api/admin/utenti");const n=$("lista-utenti");n.replaceChildren();
 $("gestione-utenti").textContent="Gestisci utenti"+(x.pending?" ("+x.pending+")":"");
 if(!x.utenti.length){const p=document.createElement("p");p.className="sub";p.textContent="Nessuna richiesta ricevuta.";n.append(p);}
 for(const u of x.utenti)n.append(rigaUtente(u));
 }catch(e){if(aperturaUtenti)msg(e.message)}
}
async function cambiaUtente(u,azione){
 if(!confirm("Confermi questa azione per @"+u.username+"?"))return;
 try{await richiesta("/api/admin/utente",{username:u.username,azione});msg("Accesso utente aggiornato.",true);await caricaUtenti()}catch(e){msg(e.message)}
}
$("gestione-utenti").onclick=()=>{aperturaUtenti=!aperturaUtenti;$("pannello-utenti").hidden=!aperturaUtenti;if(aperturaUtenti)caricaUtenti()};
$("logout-admin").onclick=async()=>{try{await richiesta("/api/admin/logout",{});location.href="/"}catch(e){msg(e.message)}};
carica();caricaUtenti();setInterval(()=>carica(true),5000);setInterval(caricaUtenti,30000);
</script></body></html>"""



# ----- Grafica originale: area utenti e accessi -----
STILE_PUBBLICO = r"""
:root{color-scheme:dark;--bg:#0e1016;--surface:#191d27;--line:#ffffff18;--white:#f7f8fb;--mute:#a6afc0;--accent:#8faaff;--green:#94e7c2}
*{box-sizing:border-box}html{scroll-behavior:smooth}body{margin:0;color:var(--white);font:15px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",system-ui,sans-serif;background:radial-gradient(ellipse at 18% 0%,#263350 0%,transparent 40%),radial-gradient(ellipse at 95% 16%,#26243d 0%,transparent 35%),var(--bg);min-height:100vh}
button,a,input{font:inherit}button,a{text-decoration:none}a{color:inherit}button{cursor:pointer}button:disabled{opacity:.5;cursor:default}
button:focus-visible,a:focus-visible,input:focus-visible{outline:2px solid #a4baff;outline-offset:3px}
.top{display:flex;align-items:center;justify-content:space-between;gap:14px;padding:18px max(22px,6vw);border-bottom:1px solid var(--line);background:#10131bc9;backdrop-filter:blur(16px)}
.brand{font-size:20px;letter-spacing:-.7px;font-weight:750}.mark{display:inline-grid;place-items:center;width:34px;height:34px;border-radius:11px;margin-right:8px;vertical-align:middle;background:linear-gradient(145deg,#d9e2ff,#7594e8);color:#15213d;font-size:19px;font-weight:800}.muted{color:var(--mute)}
.pill,.primary,.option{border:1px solid var(--line);display:inline-flex;align-items:center;justify-content:center;gap:8px;border-radius:12px;padding:11px 17px;background:#ffffff0b;color:var(--white);font-weight:620;transition:background .16s,transform .16s}.pill:hover,.option:hover{background:#ffffff18}.primary{background:#dce5ff;border-color:#dce5ff;color:#151f38}.primary:hover{background:#b9cdfc}
.shell{max-width:1220px;margin:auto;padding:42px 25px 64px}h1{font-size:clamp(34px,6vw,58px);letter-spacing:-.06em;line-height:1.04;margin:7px 0 10px}h2{font-size:25px;line-height:1.2;letter-spacing:-.035em;margin:0}p{margin:0 0 12px}.small{font-size:13px;color:var(--mute)}
.login-shell{max-width:500px;margin:auto;padding:66px 20px}.login-card{background:#191d27df;border:1px solid #ffffff20;border-radius:25px;padding:30px;box-shadow:0 30px 80px #0005}.login-card h1{font-size:36px;letter-spacing:-.045em}.login-card p{color:var(--mute);margin-bottom:20px}
label{display:block;color:#dfe4ee;font-size:13px;font-weight:620;margin:15px 0}input{display:block;padding:13px 15px;border:1px solid #ffffff25;background:#0e1119;color:var(--white);border-radius:11px;width:100%;margin-top:5px}
.login-card button[type=submit]{width:100%;margin-top:10px}.tabs{display:flex;gap:5px;background:#0b0d13;border:1px solid var(--line);padding:4px;border-radius:12px;margin:20px 0}.tabs button{flex:1;background:transparent;color:var(--mute);border:0;border-radius:9px;padding:9px;font-weight:650}.tabs button.active{background:#292f40;color:white}
.message{margin:14px 0 0;min-height:20px;color:#ffb5b5;font-size:14px;overflow-wrap:anywhere}.message.ok{color:var(--green)}[hidden]{display:none!important}
.home-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:18px;margin-top:30px}.home-link{display:block;position:relative;padding:28px;border-radius:24px;border:1px solid var(--line);min-height:200px;background:linear-gradient(140deg,#283650,#191e2a 75%);box-shadow:0 20px 50px #0002;transition:transform .18s,border .18s}.home-link.admin{background:linear-gradient(140deg,#36314a,#191e2a 75%)}.home-link:hover{transform:translateY(-3px);border-color:#ffffff50}.home-link h2{margin-bottom:10px}.home-link .arrow{position:absolute;bottom:25px;right:26px;font-size:27px}.home-link p{color:var(--mute)}
.hero{padding:10px 0 29px}.hero p{color:var(--mute);font-size:16px}.filters{display:flex;gap:8px;flex-wrap:wrap;margin:0 0 32px}.filters button.active{background:#e2e8fb;color:#19243e;border-color:#e2e8fb}
.catalog-section{margin:0 0 35px}.section-title{display:flex;justify-content:space-between;align-items:center;margin-bottom:16px;gap:8px}.gridcards{display:grid;grid-template-columns:repeat(auto-fill,minmax(230px,1fr));gap:16px}
.link-card{position:relative;display:flex;flex-direction:column;border:1px solid var(--line);border-radius:18px;overflow:hidden;background:#1a1f2c;min-width:0;box-shadow:0 12px 30px #0003;transition:transform .18s,border-color .18s}.link-card:hover{transform:translateY(-3px);border-color:#ffffff35}
.cover{height:108px;padding:16px;display:flex;align-items:flex-end;position:relative;isolation:isolate;overflow:hidden;background:radial-gradient(ellipse at 85% 20%,#b5f2d955,transparent 55%),linear-gradient(145deg,#2c5357,#16363b)}.film-tv .cover{background:radial-gradient(ellipse at 85% 10%,#d1b3ff66,transparent 55%),linear-gradient(145deg,#43336e,#25263e)}.cover:before{content:"";position:absolute;right:-20px;top:-50px;width:145px;height:145px;border:1px solid #ffffff20;border-radius:50%;box-shadow:0 0 0 25px #ffffff08,0 0 0 50px #ffffff06;z-index:-1}.cover-label{font-size:12px;font-weight:700;letter-spacing:.02em;color:#e3e7ed}
.card-body{padding:17px 18px 19px;display:flex;flex-direction:column;flex:1}.card-body h3{margin:0 0 8px;letter-spacing:-.02em;font-size:20px;line-height:1.25;overflow-wrap:anywhere}.card-body p{color:#c4cbd9;font-size:14px;overflow-wrap:anywhere;line-height:1.45;margin:0 0 12px}.card-body .go{color:#b6c8ff;font-weight:750;text-decoration:underline;text-underline-offset:3px}.card-state{font-size:12px;color:var(--mute);margin-top:auto}.card-state.ready{color:var(--green)}
.open-button{margin-top:12px;display:flex;align-items:center;justify-content:center;gap:7px;border-radius:10px;padding:9px 13px;background:#dce5ff;color:#18233b;font-weight:700;text-decoration:none}.open-button:hover{background:#b9cdfc}
.empty{border:1px dashed #ffffff25;border-radius:15px;color:var(--mute);padding:28px 20px;text-align:center;background:#171b2466}.bar-right{display:flex;align-items:center;gap:12px}.bar-right button{padding:8px 13px}.nav-back{font-size:13px;color:#c3d0eb}
@media(max-width:600px){.top{padding:13px 16px}.brand{font-size:17px}.shell{padding:29px 16px 40px}.login-shell{padding:32px 16px}.login-card{padding:23px}.home-grid{grid-template-columns:1fr}.gridcards{grid-template-columns:repeat(2,minmax(0,1fr));gap:11px}.cover{height:80px;padding:11px}.card-body{padding:13px}.card-body h3{font-size:17px}.bar-right .muted{display:none}.section-title h2{font-size:21px}}
@media(max-width:365px){.gridcards{grid-template-columns:1fr}}
@media(prefers-reduced-motion:reduce){*{scroll-behavior:auto!important;transition:none!important}}
"""

PAGINA_HOME = r"""<!doctype html><html lang="it"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>AllFreeSites · Accesso</title><style>__STYLE__</style></head>
<body><header class="top"><a href="/" class="brand"><span class="mark">A</span>AllFreeSites</a></header>
<main class="shell" style="max-width:900px;padding-top:12vh"><h1>Accedi al tuo spazio</h1><p class="muted">Scegli l'area riservata che vuoi utilizzare.</p>
<div class="home-grid">
<a class="home-link" href="/utenti"><h2>Area utenti</h2><p>Sport, film e serie TV.</p><span class="arrow" aria-hidden="true">→</span></a>
<a class="home-link admin" href="/admin"><h2>Amministratore</h2><p>Gestisci collegamenti, categorie e richieste di accesso.</p><span class="arrow" aria-hidden="true">→</span></a>
</div></main></body></html>"""

PAGINA_LOGIN = r"""<!doctype html><html lang="it"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>AllFreeSites · Accesso</title><style>__STYLE__</style></head>
<body><header class="top"><a href="/" class="brand"><span class="mark">A</span>AllFreeSites</a><a href="/" class="nav-back">Cambia area</a></header>
<main class="login-shell"><section class="login-card">
<h1 id="titolo">Accedi</h1><p id="descrizione"></p>
<div id="tabs" class="tabs" hidden><button type="button" class="active" id="tab-login">Accedi</button><button type="button" id="tab-register">Richiedi accesso</button></div>
<form id="modulo"><label id="campo-nome" hidden>Nome<input id="nome" name="nome" autocomplete="name" maxlength="80"></label>
<label>Nome utente<input id="username" name="username" autocomplete="username" required maxlength="80" autocapitalize="off" spellcheck="false"></label>
<label>Password<input id="password" name="password" type="password" autocomplete="current-password" required maxlength="128"></label>
<button id="invia" class="primary" type="submit">Accedi</button></form>
<div id="messaggio" class="message" aria-live="polite"></div></section></main>
<script>
const admin=__IS_ADMIN__, TOKEN="__AUTH_TOKEN__";
const $=id=>document.getElementById(id);
let nuova=false;
function modo(v){
 nuova=v; $("titolo").textContent=admin?"Accesso amministratore":(nuova?"Richiedi accesso":"Bentornato");
 $("descrizione").textContent=admin?"Accedi al tuo pannello di gestione.":(nuova?"Crea un account. Potrai entrare quando l'amministratore avrà approvato la richiesta.":"Accedi al catalogo con il tuo account autorizzato.");
 $("tabs").hidden=admin;$("campo-nome").hidden=!nuova;$("nome").required=nuova;
 $("password").autocomplete=nuova?"new-password":"current-password";$("password").minLength=nuova?12:1;
 $("invia").textContent=nuova?"Invia richiesta":"Accedi";
 $("tab-login").classList.toggle("active",!nuova);$("tab-register").classList.toggle("active",nuova);
 $("messaggio").textContent="";$("messaggio").classList.remove("ok");
}
$("tab-login").onclick=()=>modo(false);$("tab-register").onclick=()=>modo(true);
$("modulo").onsubmit=async e=>{
 e.preventDefault();$("invia").disabled=true;
 try{
  const path=admin?"/auth/admin":(nuova?"/auth/register":"/auth/user");
  const r=await fetch(path,{method:"POST",headers:{"Content-Type":"application/json","X-Auth-Token":TOKEN},body:JSON.stringify({username:$("username").value,password:$("password").value,nome:$("nome").value})});
  const x=await r.json();if(!r.ok)throw Error(x.errore||"Impossibile accedere.");
  if(nuova){$("password").value="";modo(false);$("messaggio").classList.add("ok");$("messaggio").textContent="Richiesta inviata! Accedi quando sarà stata approvata."}
  else location.replace(admin?"/admin":"/utenti");
 }catch(err){$("messaggio").classList.remove("ok");$("messaggio").textContent=err.message}finally{$("invia").disabled=false}
};
modo(false);
</script></body></html>"""

PAGINA_UTENTI = r"""<!doctype html><html lang="it"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>AllFreeSites · Catalogo</title><style>__STYLE__</style></head>
<body><header class="top"><a href="/utenti" class="brand"><span class="mark">A</span>AllFreeSites</a><div class="bar-right"><span id="utente" class="muted"></span><button type="button" id="esci" class="pill">Esci</button></div></header>
<main class="shell">
<div class="hero"><h1>Il tuo catalogo</h1><p>Scegli una categoria e apri i collegamenti disponibili.</p></div>
<div class="filters" aria-label="Filtra categoria"><button class="pill active" data-filtro="tutti">Tutti</button><button class="pill" data-filtro="sport">Sport</button><button class="pill" data-filtro="film-tv">Film e Serie TV</button></div>
<div id="stato-catalogo" class="small" role="status">Caricamento dei collegamenti…</div>
<div id="catalogo"></div>
</main><script>
const TOKEN="__AUTH_TOKEN__"; let filtro="tutti", dati=[];
const $=id=>document.getElementById(id);
function el(tag,classe,testo){const n=document.createElement(tag);if(classe)n.className=classe;if(testo!==undefined)n.textContent=testo;return n}
function urlValido(s){try{const u=new URL(s);return (u.protocol==="https:"||u.protocol==="http:")&&!u.username&&!u.password}catch(e){return false}}
function rendiLink(a,url){if(urlValido(url)){a.href=url;a.target="_blank";a.rel="noopener noreferrer";return true}return false}
function card(s,g){
 const c=el("article","link-card "+g.id);
 const cover=el("div","cover");cover.append(el("span","cover-label",g.nome));
 const b=el("div","card-body");b.append(el("h3","",s.titolo));
 const v=s.visualizzazione;
 if(v.prima||v.dopo){const p=el("p","");p.append(document.createTextNode(v.prima));const a=el("a","go",v.cliccabile);rendiLink(a,s.link);p.append(a,document.createTextNode(v.dopo));b.append(p)}
 const pronto=!!s.link&&urlValido(s.link);
 b.append(el("span","card-state "+(pronto?"ready":""),pronto?"Disponibile":"In aggiornamento / non disponibile"));
 if(pronto){const a=el("a","open-button",(!v.prima&&!v.dopo)?v.cliccabile:"Apri sito");rendiLink(a,s.link);b.append(a)}
 else if(!v.prima&&!v.dopo){b.append(el("p","",v.cliccabile))}
 c.append(cover,b);return c;
}
function render(){
 const root=$("catalogo");root.replaceChildren();
 for(const g of dati){
  if(filtro!=="tutti"&&filtro!==g.id)continue;
  const section=el("section","catalog-section"), head=el("div","section-title");
  head.append(el("h2","",g.nome),el("span","small",g.siti.length+(g.siti.length===1?" sito":" siti")));
  section.append(head);
  if(!g.siti.length)section.append(el("div","empty","Nessun collegamento in questa categoria."));
  else{const grid=el("div","gridcards");for(const s of g.siti)grid.append(card(s,g));section.append(grid)}
  root.append(section);
 }
}
async function carica(){
 try{
  const r=await fetch("/api/catalogo",{cache:"no-store"});
  if(r.status===401||r.status===403){location.replace("/utenti");return}
  if(!r.ok)throw Error();
  const x=await r.json();$("utente").textContent=x.nome||"";dati=x.categorie;$("stato-catalogo").textContent="";render();
 }catch(e){$("stato-catalogo").textContent="Impossibile aggiornare il catalogo. Nuovo tentativo tra poco."}
}
for(const b of document.querySelectorAll("[data-filtro]"))b.onclick=()=>{filtro=b.dataset.filtro;document.querySelectorAll("[data-filtro]").forEach(t=>t.classList.toggle("active",t===b));render()};
$("esci").onclick=async()=>{try{const r=await fetch("/auth/logout-user",{method:"POST",headers:{"Content-Type":"application/json","X-Auth-Token":TOKEN},body:"{}"});if(!r.ok)throw Error();location.replace("/")}catch(e){$("stato-catalogo").textContent="Disconnessione non riuscita. Riprova."}};
carica();setInterval(carica,20000);
</script></body></html>"""


def pagina_pubblica(template, admin=False):
    return template.replace("__STYLE__",STILE_PUBBLICO).replace("__AUTH_TOKEN__",AUTH_TOKEN).replace("__IS_ADMIN__","true" if admin else "false")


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
    try:
        inizializza()
    except Exception as e:
        print("Impossibile inizializzare il servizio:",str(e),flush=True)
        return risposta(start_response,503,"Il servizio non è ancora configurato o il database non risponde.","text/plain")
    if percorso=="/healthz" and metodo=="GET":
        return risposta(start_response,200,"OK","text/plain")

    # Due aree completamente separate, senza esportare dati privati.
    if metodo=="GET":
        if percorso in ("/","/index.html"):
            return risposta(start_response,200,pagina_pubblica(PAGINA_HOME),"text/html")
        if percorso in ("/admin","/admin/"):
            html=PAGINA_ADMIN.replace("__TOKEN__",TOKEN) if sessione(environ,"admin") else pagina_pubblica(PAGINA_LOGIN,True)
            return risposta(start_response,200,html,"text/html")
        if percorso in ("/utenti","/utenti/","/catalogo","/catalogo/"):
            html=pagina_pubblica(PAGINA_UTENTI if sessione(environ,"user") else PAGINA_LOGIN)
            return risposta(start_response,200,html,"text/html")
        if percorso=="/api/catalogo":
            u=sessione(environ,"user")
            if not u:
                return risposta(start_response,401,{"errore":"Accesso utenti richiesto."})
            return risposta(start_response,200,{**catalogo(),"nome":nome_visitatore(u)})
        if percorso in ("/api/siti","/api/esporta","/api/admin/utenti"):
            if not sessione(environ,"admin"):
                return risposta(start_response,401,{"errore":"Accesso amministratore richiesto."})
            if percorso=="/api/siti":
                return risposta(start_response,200,stato_completo())
            if percorso=="/api/admin/utenti":
                return risposta(start_response,200,elenco_utenti())
            with lock:
                testo=esporta_csv(siti)
            return risposta(start_response,200,testo,"text/csv",[("Content-Disposition",'attachment; filename="siti.csv"')])
        return risposta(start_response,404,{"errore":"Pagina non trovata."})

    if metodo!="POST":
        return risposta(start_response,405,{"errore":"Metodo non consentito."})

    try:
        # Le richieste di login e registrazione hanno un token distinto.
        if percorso in ("/auth/admin","/auth/user","/auth/register","/auth/logout-user"):
            if not confronta(environ.get("HTTP_X_AUTH_TOKEN",""),AUTH_TOKEN):
                return risposta(start_response,403,{"errore":"Ricarica la pagina e riprova."})
            dati=leggi_json(environ,8192)
            if percorso=="/auth/logout-user":
                return risposta(start_response,200,{"ok":True},extra=[header_cookie("user")])
            raw=dati.get("username","")
            account=raw.casefold()[:80] if isinstance(raw,str) else ""
            if not limita(environ,"register" if percorso=="/auth/register" else "login",account):
                return risposta(start_response,429,{"errore":"Troppi tentativi. Riprova tra qualche minuto."})
            if percorso=="/auth/register":
                registra_utente(dati)
                return risposta(start_response,200,{"ok":True})
            if percorso=="/auth/admin":
                admin,pwd,_,_=variabili()
                if not isinstance(dati.get("password"),str) or not (isinstance(raw,str) and confronta(raw.strip(),admin) and confronta(dati["password"],pwd)):
                    return risposta(start_response,401,{"errore":"Nome utente o password non validi."})
                cookie,ttl=crea_sessione("admin",admin)
                return risposta(start_response,200,{"ok":True},extra=[header_cookie("admin",cookie,ttl)])
            u,errore=controlla_login_utente(dati)
            if errore:
                return risposta(start_response,401,{"errore":errore})
            cookie,ttl=crea_sessione("user",u["username"],u["rev"],u["uid"])
            return risposta(start_response,200,{"ok":True},extra=[header_cookie("user",cookie,ttl)])

        # Tutte le modifiche, anche via URL o richiesta diretta, sono solo admin.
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
        if percorso=="/api/admin/utente":
            return risposta(start_response,200,modifica_utente(dati))
        if percorso=="/api/admin/logout":
            return risposta(start_response,200,{"ok":True},extra=[header_cookie("admin")])
        return risposta(start_response,404,{"errore":"Pagina non trovata."})
    except (ValueError,KeyError,TypeError,csv.Error) as e:
        return risposta(start_response,400,{"errore":str(e)})
    except OSError:
        return risposta(start_response,503,{"errore":"Database non disponibile: la modifica non è stata salvata. Riprova."})
