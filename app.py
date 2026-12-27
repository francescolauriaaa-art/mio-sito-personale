# -*- coding: utf-8 -*-
"""Link automatici: pannello locale per un massimo di 50 siti.
Python 3, nessuna libreria aggiuntiva per i siti HTML normali.
Configurazione modificabile nel browser oppure nel file siti.csv.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import threading
import time
import unicodedata
from urllib.parse import urljoin, urlsplit
from urllib.request import Request, urlopen
import webbrowser

# ===== IMPOSTAZIONI GENERALI =====
MAX_SITI = 50
INTERVALLO_SECONDI = 300  # Ogni 5 minuti, al termine del ciclo precedente.
PORTA = 8766
HOST = "127.0.0.1"      # Pannello privato sul tuo computer.
LIMITE_BYTES = 12 * 1024 * 1024
FILE_SITI = Path(__file__).resolve().with_name("siti.csv")
# ================================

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


def leggi_pagina(sito):
    sorgente = sito["url"]
    richiesta = Request(sorgente, headers={
        "User-Agent": "LinkAutomatico/2.3 (public hyperlink monitor)",
        "Accept": "text/html,application/xhtml+xml"
    })
    with urlopen(richiesta, timeout=25) as risposta:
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


browser_slots = threading.Semaphore(2)

def leggi_con_browser(sito):
    try:
        from playwright.sync_api import sync_playwright
    except ImportError:
        raise RuntimeError("Modalità JavaScript: installa Playwright (vedi LEGGIMI.txt).")
    with browser_slots, sync_playwright() as p:
        browser = p.chromium.launch(headless=True)
        try:
            pagina = browser.new_page()
            risposta = pagina.goto(sito["url"], wait_until="domcontentloaded", timeout=25000)
            if risposta and risposta.status >= 400:
                raise RuntimeError("Il sito ha risposto con HTTP " + str(risposta.status))
            scadenza = time.monotonic() + 15
            while True:
                try:
                    return trova_link(pagina.content(), pagina.url, sito["frase"], sito["parola"])
                except LookupError:
                    if time.monotonic() >= scadenza:
                        raise
                    pagina.wait_for_timeout(1000)
        finally:
            browser.close()


CAMPI = ["titolo", "url", "frase", "parola", "testo_pubblicato", "testo_link", "browser"]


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


def leggi_csv():
    if not FILE_SITI.exists():
        return []
    with FILE_SITI.open(encoding="utf-8-sig", newline="") as f:
        prima = f.readline()
        f.seek(0)
        if not prima.strip():
            return []
        r = csv.DictReader(f, delimiter=";" if ";" in prima else ",")
        if not {"url", "frase", "parola"}.issubset(set(r.fieldnames or [])):
            raise ValueError("Intestazione di siti.csv non valida. Usa il file originale.")
        return valida_siti(list(r))


def salva_csv(siti):
    tmp = FILE_SITI.with_suffix(".tmp")
    with tmp.open("w", encoding="utf-8-sig", newline="") as f:
        w = csv.DictWriter(f, fieldnames=CAMPI, delimiter=";")
        w.writeheader()
        for sito in siti:
            w.writerow({c: ("si" if sito[c] else "") if c == "browser" else sito[c] for c in CAMPI})
    os.replace(tmp, FILE_SITI)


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


def leggi_sito(sito):
    try:
        link = leggi_con_browser(sito) if sito["browser"] else leggi_pagina(sito)
        print("[OK]", sito["titolo"], "->", link, flush=True)
        return {"stato":"ok", "link":link, "controllato":ora(), "messaggio":None}
    except Exception as errore:
        msg = str(errore).strip() or type(errore).__name__
        print("[ERRORE]", sito["titolo"], ":", msg, flush=True)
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
        salva_csv(nuovi)
        siti = nuovi
        risultati = {s["id"]:risultati.get(s["id"],attesa()) for s in siti}
        versione += 1
    evento.set()
    return stato_completo()


PAGINA = r"""<!doctype html>
<html lang="it">
<head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>I miei collegamenti — Versione 2.3</title>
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
label{display:block;font-weight:600;font-size:13px}input[type=text],input[type=url]{display:block;width:100%;margin-top:5px;border:1px solid #cbd4df;border-radius:7px;padding:11px 12px;font:inherit;color:var(--ink)}
input:focus{outline:2px solid #9bbaf2;outline-offset:1px}.note{font-weight:400;color:var(--muted);font-size:12px}.check{display:flex;align-items:center;gap:8px;margin-top:3px}
.form-foot{display:flex;gap:8px;justify-content:flex-end;margin-top:17px}
#messaggio{min-height:22px;color:#a72b2b;font-size:13px;margin-bottom:4px}#messaggio.ok{color:#197449}
#lista{display:grid;gap:10px}.card{display:flex;justify-content:space-between;gap:14px;align-items:center;min-width:0}.info{min-width:0;flex:1}
h3{font-size:17px;margin:0 0 5px;overflow-wrap:anywhere}.frase{margin:0 0 6px;overflow-wrap:anywhere;font-size:15px}a[href]{color:var(--blue);text-decoration:underline;font-weight:650}a:not([href]){color:inherit;text-decoration:none}
.meta{color:var(--muted);font-size:12px;overflow-wrap:anywhere}.meta.errore{color:#a72b2b}.meta.ok{color:#197449}.edit{display:flex;gap:6px;flex-wrap:wrap}.edit button{padding:7px 9px;font-size:13px}.danger{color:#a72b2b}
.empty{padding:45px 20px;text-align:center;border:1px dashed #cbd4df;border-radius:12px;color:var(--muted);background:#fafbfd}.empty strong{display:block;color:var(--ink);margin-bottom:5px}
[hidden]{display:none!important}@media(max-width:620px){main{padding:22px 14px}.fields{grid-template-columns:1fr}.card{align-items:flex-start;flex-direction:column}.panel,.card{padding:16px}}
</style></head>
<body><main>
<header>
<div><h1>I miei collegamenti</h1><p id="contatore" class="sub">Versione 2.3 · Caricamento…</p></div>
<div class="actions"><button id="aggiorna" type="button">Aggiorna tutti</button><button id="aggiungi" class="primary" type="button">+ Aggiungi sito</button></div>
</header>
<div id="messaggio" role="status" aria-live="polite"></div>
<section id="editor" class="panel" hidden>
<h2 id="editor-titolo">Aggiungi sito</h2>
<form id="modulo"><div class="fields">
<label>Titolo<input type="text" name="titolo" placeholder="Il nome che vuoi mostrare" maxlength="2000"></label>
<label>Indirizzo del sito<input type="url" name="url" required placeholder="https://esempio.it/pagina" maxlength="2000"></label>
<label class="wide">Frase da cercare nel sito<input type="text" name="frase" required placeholder="Il catalogo aggiornato è disponibile qui" maxlength="2000"></label>
<label class="wide">Testo esatto del collegamento sul sito originale<input type="text" name="parola" required placeholder="Malaga" maxlength="2000"></label>
<label>Testo da visualizzare <span class="note">(facoltativo)</span><input type="text" name="testo_pubblicato" placeholder="Es. Città" maxlength="2000"><span class="note">Scrivi ciò che vuoi: il testo sarà interamente cliccabile.</span></label>
<label>Solo una parte del testo cliccabile <span class="note">(facoltativo)</span><input type="text" name="testo_link" placeholder="Es. Città" maxlength="2000"><span class="note">Lascia vuoto per rendere cliccabile tutto il testo. Se la parte scelta non compare, resta tutto cliccabile.</span></label>
<label class="check wide"><input type="checkbox" name="browser"> Modalità JavaScript <span class="note">(richiede Playwright)</span></label>
</div><div class="form-foot"><button id="annulla" type="button">Annulla</button><button id="salva" class="primary" type="submit">Salva sito</button></div></form>
</section>
<section id="lista" aria-label="Elenco dei collegamenti"></section>
</main><script>
const TOKEN = "__TOKEN__";
let dati={siti:[],versione:0,massimo:50,in_corso:false}, modificaId=null, occupato=false;
const $=id=>document.getElementById(id);
const campi=["titolo","url","frase","parola","testo_pubblicato","testo_link","browser"];
function msg(t,ok=false){$("messaggio").textContent=t;$("messaggio").classList.toggle("ok",ok)}
async function richiesta(url,body){
 const opts=body===undefined?{cache:"no-store"}:{method:"POST",headers:{"Content-Type":"application/json","X-Link-Token":TOKEN},body:JSON.stringify(body),cache:"no-store"};
 const r=await fetch(url,opts);const x=await r.json();if(!r.ok)throw Error(x.errore||"Errore del programma.");return x;
}
function bottone(t,azione,classe=""){const b=document.createElement("button");b.type="button";b.textContent=t;b.className=classe;b.onclick=azione;return b;}
function visualizza(){
 $("contatore").textContent=dati.siti.length+" / "+dati.massimo+" siti"+(dati.in_corso?" · Aggiornamento in corso":" · Controllo automatico")+" · Versione 2.3";
 $("aggiungi").disabled=dati.siti.length>=dati.massimo || occupato;
 $("aggiorna").disabled=!dati.siti.length || dati.in_corso || occupato;
 const lista=$("lista");lista.replaceChildren();
 if(!dati.siti.length){const e=document.createElement("div");e.className="empty";const b=document.createElement("strong");b.textContent="Nessun sito configurato";e.append(b,"Clicca su Aggiungi sito per iniziare.");lista.append(e);return}
 for(const s of dati.siti){
  const card=document.createElement("article");card.className="card";
  const info=document.createElement("div");info.className="info";
  const titolo=document.createElement("h3");titolo.textContent=s.titolo;info.append(titolo);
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
carica();setInterval(()=>carica(true),2500);
</script></body></html>"""


class Server(BaseHTTPRequestHandler):
    def invia(self, codice, tipo, contenuto):
        dati = contenuto.encode("utf-8")
        self.send_response(codice)
        self.send_header("Content-Type", tipo + "; charset=utf-8")
        self.send_header("Content-Length", str(len(dati)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "no-referrer")
        self.end_headers()
        self.wfile.write(dati)

    def json(self, codice, oggetto):
        self.invia(codice, "application/json", json.dumps(oggetto, ensure_ascii=False))

    def host_valido(self):
        # Protezione del pannello locale da richieste provenienti da altri domini.
        host = self.headers.get("Host", "").split(":")[0].lower()
        return host in {"127.0.0.1", "localhost"}

    def do_GET(self):
        if not self.host_valido():
            self.json(403, {"errore":"Accesso non autorizzato."})
            return
        percorso = urlsplit(self.path).path
        if percorso in ("/", "/index.html"):
            self.invia(200, "text/html", PAGINA.replace("__TOKEN__", TOKEN))
        elif percorso == "/api/siti":
            self.json(200, stato_completo())
        else:
            self.json(404, {"errore":"Pagina non trovata."})

    def do_POST(self):
        if not self.host_valido() or not secrets.compare_digest(self.headers.get("X-Link-Token", ""), TOKEN):
            self.json(403, {"errore":"Accesso non autorizzato."})
            return
        try:
            if self.headers.get_content_type() != "application/json":
                raise ValueError("Formato della richiesta non valido.")
            lunghezza = int(self.headers.get("Content-Length", "0"))
            if not 0 < lunghezza <= 1024 * 1024:
                raise ValueError("Richiesta troppo grande o vuota.")
            dati = json.loads(self.rfile.read(lunghezza))
            if not isinstance(dati, dict):
                raise ValueError("Richiesta non valida.")
            percorso = urlsplit(self.path).path
            if percorso == "/api/siti":
                self.json(200, cambia_siti(dati.get("siti"), dati.get("versione")))
            elif percorso == "/api/aggiorna":
                evento.set()
                self.json(200, stato_completo())
            else:
                self.json(404, {"errore":"Pagina non trovata."})
        except (ValueError, KeyError, TypeError) as e:
            self.json(400, {"errore":str(e)})
        except OSError as e:
            self.json(500, {"errore":"Impossibile salvare il file siti.csv: "+str(e)})

    def log_message(self, formato, *args):
        pass


def avvia():
    global siti, risultati
    try:
        siti = leggi_csv()
        risultati = {s["id"]:attesa() for s in siti}
        if not FILE_SITI.exists():
            salva_csv(siti)
    except Exception as e:
        print("Errore nella configurazione:", e, flush=True)
        return
    try:
        with ThreadingHTTPServer((HOST, PORTA), Server) as server:
            threading.Thread(target=aggiorna, daemon=True).start()
            url = f"http://{HOST}:{PORTA}"
            print("Programma attivo - versione 2.3:", url, flush=True)
            print("Lascia questa finestra aperta. Per interrompere premi Ctrl+C.", flush=True)
            if os.environ.get("APRI_BROWSER", "1") != "0":
                threading.Thread(target=webbrowser.open, args=(url,), daemon=True).start()
            try:
                server.serve_forever()
            except KeyboardInterrupt:
                print("\nProgramma arrestato.", flush=True)
    except OSError as e:
        print("Impossibile avviare il server. Controlla che non sia già aperto:", e, flush=True)


if __name__ == "__main__":
    avvia()
