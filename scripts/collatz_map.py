"""Write docs/collatz/index.html: the Collatz map.

It links every section of docs/COLLATZ_NOTES.md, every Collatz Lean node and every
script in scripts/collatz/ into one page, grouped by the part of the problem each
belongs to. The grouping lives in scripts/collatz/map.yaml; titles, scripts and node
status are read from their own files, so the page never needs hand-editing.

Run on its own (python3 scripts/collatz_map.py) or through scripts/graph.py.
"""
import html
import os
import re
import sys

import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import graph  # noqa: E402
import node_html  # noqa: E402
import wheel  # noqa: E402

REPO = "https://github.com/golfbum71/RNS-Sieve-Network"
NOTES = "docs/COLLATZ_NOTES.md"
NOTES_URL = f"{REPO}/blob/main/{NOTES}"
SCRIPTS_URL = f"{REPO}/blob/main/scripts/collatz"


def map_nodes():
    """Names of the nodes placed on the Collatz map (their pages link back to it)."""
    spec = yaml.safe_load(open(os.path.join(HERE, "collatz", "map.yaml"), encoding="utf-8"))
    return {n for t in spec["themes"] for n in t.get("nodes") or []}


def esc(text):
    return html.escape(str(text or ""), quote=True)


def slug(heading):
    """GitHub's anchor for a markdown heading."""
    s = heading.strip().lower()
    s = re.sub(r"[^\w\- ]", "", s)
    return s.replace(" ", "-")


def read_sections():
    """{number: (title, date, anchor)} from the '## N. Title (date)' headings."""
    out = {}
    for line in open(os.path.join(ROOT, NOTES), encoding="utf-8"):
        m = re.match(r"^## (\d+)\. (.*)$", line.rstrip("\n"))
        if not m:
            continue
        num, rest = int(m.group(1)), m.group(2)
        d = re.match(r"^(.*?)\s*\(([^()]*)\)$", rest)
        title, date = (d.group(1), d.group(2)) if d else (rest, "")
        out[num] = (title, date, slug(f"{num}. {rest}"))
    return out


def read_scripts():
    """[(script, what it reproduces, [sections])] from the README table."""
    out = []
    for line in open(os.path.join(HERE, "collatz", "README.md"), encoding="utf-8"):
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 3 or not cells[0].startswith("`"):
            continue
        out.append((cells[0].strip("`"), cells[1], [int(x) for x in re.findall(r"\d+", cells[2])]))
    return out


def read_doors():
    """The 'Doors closed' and 'Doors open' lists of section 44."""
    text = open(os.path.join(ROOT, NOTES), encoding="utf-8").read()
    def items(head, stop):
        block = text.split(head, 1)[1].split(stop, 1)[0]
        return [m.group(1) for m in re.finditer(r"^\d+\. (.*)$", block, re.M)]
    return (items("**Doors closed (bridge out).**", "**Doors open.**"),
            items("**Doors open.**", "**How cornered"))


def inline(text, sections):
    """Light markdown (bold, code) plus links on every 'section N' reference."""
    s = esc(text)
    s = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", s)
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)

    def link_nums(m):
        return re.sub(r"\d+", lambda n: sec_link(int(n.group(0)), sections, short=True), m.group(0))
    return re.sub(r"sections? \d+(?:(?:, | and |–)\d+)*", link_nums, s)


def sec_link(num, sections, short=False):
    if num not in sections:
        return str(num)
    title, _, anchor = sections[num]
    text = str(num) if short else f"{num}. {esc(title)}"
    return f'<a href="{NOTES_URL}#{anchor}" title="{esc(title)}">{text}</a>'


def node_chip(name, nodes, claims=()):
    n = nodes[name]
    kind = graph.node_kind(n)
    link = f'<a class="nodelink" href="../nodes/{esc(name)}.html">{esc(name)}</a>'
    extra = "".join(f'<a class="nodelink" href="../nodes/{esc(name)}.html#{esc(c.lower())}">{esc(c)}</a>'
                    for c in claims)
    return (f'<span class="nodechip k-{kind}" title="{esc(node_html.KIND[kind])}">'
            f'<svg width="12" height="12"><circle cx="6" cy="6" r="4.5"/></svg>{link}</span>{extra}')


CSS = """
.goal { border: 1px solid var(--accent); border-radius: 10px; padding: 12px 16px; background: var(--panel);
  text-align: center; font-size: 16px; }
.cols { display: grid; grid-template-columns: repeat(3, 1fr); gap: 14px; margin: 14px 0; }
@media (max-width: 760px) { .cols { grid-template-columns: 1fr; } }
.col h3 { margin: 0 0 4px; font-size: 16px; }
.col .cnote { font-size: 13px; color: var(--ink2); margin-bottom: 10px; }
.card { display: block; border: 1px solid var(--line); border-radius: 10px; padding: 10px 12px; margin: 0 0 10px;
  background: var(--panel); color: var(--ink); }
.card:hover { border-color: var(--accent); text-decoration: none; }
.card .ct { font-weight: 600; }
.card .cm { font-size: 12px; color: var(--ink2); margin-top: 3px; }
.base { display: grid; grid-template-columns: 1fr 1fr; gap: 14px; }
@media (max-width: 760px) { .base { grid-template-columns: 1fr; } }
.nodechip { display: inline-flex; align-items: center; gap: 4px; margin: 0 4px 6px 0; }
.nodechip .nodelink { margin: 0; }
.nodechip svg circle { stroke-width: 2; }
.k-verified svg circle { fill: var(--verified-f); stroke: var(--verified-s); }
.k-conditional_built svg circle { fill: var(--verified-f); stroke: var(--amber-s); stroke-width: 3; }
.k-cited_rest svg circle { fill: var(--verified-f); stroke: var(--cited-s); stroke-width: 3; }
.k-draft svg circle { fill: var(--hollow); stroke: var(--verified-s); stroke-dasharray: 2 2; }
.theme { border-top: 1px solid var(--line2); padding-top: 6px; margin-top: 22px; scroll-margin-top: 70px; }
.theme h3 { margin: 6px 0 4px; font-size: 18px; }
.theme .col-tag { font-size: 12px; color: var(--ink2); }
table { border-collapse: collapse; width: 100%; font-size: 14px; }
td, th { border-bottom: 1px solid var(--line2); padding: 5px 6px; text-align: left; vertical-align: top; }
th { color: var(--ink2); font-weight: 600; font-size: 12px; text-transform: uppercase; letter-spacing: .04em; }
ol.doors li { margin: 7px 0; }
.claimrow { font-size: 14px; margin: 4px 0 0 18px; }
"""


def main():
    spec = yaml.safe_load(open(os.path.join(HERE, "collatz", "map.yaml"), encoding="utf-8"))
    sections = read_sections()
    scripts = read_scripts()
    closed, opened = read_doors()
    nodes = graph.load_nodes()
    themes = {t["key"]: t for t in spec["themes"]}

    # Every section in exactly one theme; every node named must exist.
    owner = {}
    for t in spec["themes"]:
        for s in t["sections"]:
            if s in owner:
                sys.exit(f"collatz map: section {s} is in both {owner[s]} and {t['key']}")
            if s not in sections:
                sys.exit(f"collatz map: section {s} ({t['key']}) is not in {NOTES}")
            owner[s] = t["key"]
        for name in t.get("nodes") or []:
            if name not in nodes:
                sys.exit(f"collatz map: node {name} ({t['key']}) does not exist")
    missing = sorted(set(sections) - set(owner))
    if missing:
        sys.exit(f"collatz map: sections {missing} are in no theme; add them to scripts/collatz/map.yaml")
    collatz_nodes = sorted({n for t in spec["themes"] for n in t.get("nodes") or []},
                           key=lambda n: nodes[n]["order"])
    col_title = {c["key"]: c["title"] for c in spec["columns"]}

    def card(t):
        return (f'<a class="card" href="#{esc(t["key"])}"><div class="ct">{esc(t["title"])}</div>'
                f'<div class="cm">{len(t["sections"])} section{"s" * (len(t["sections"]) != 1)}'
                f'{" · Lean: " + ", ".join(t.get("nodes")) if t.get("nodes") else ""}</div></a>')

    body = ('<h1>The Collatz map</h1>'
            '<div class="title">How the notes, the Lean nodes and the scripts fit together</div>'
            f'<p>Every section of the <a href="{NOTES_URL}">Collatz notes</a>, every Collatz node of the '
            'network and every script that reproduces a measurement, placed by the part of the problem it '
            'serves. The nodes also stay on <a href="../index.html">the RNS wheel</a>, where they connect '
            'to the rest of the network. Nothing here proves the Collatz conjecture.</p>')
    body += f'<div class="goal">{esc(" ".join(spec["goal"].split()))}</div><div class="cols">'
    for c in spec["columns"]:
        body += (f'<div class="col"><h3>{esc(c["title"])}</h3>'
                 f'<div class="cnote">{esc(" ".join(c["note"].split()))}</div>')
        body += "".join(card(t) for t in spec["themes"] if t.get("column") == c["key"])
        body += "</div>"
    body += '</div><div class="base">' + "".join(card(themes[k]) for k in spec["base"]) + "</div>"

    body += "<h2>Lean nodes</h2><table><tr><th>Node</th><th>What it proves</th></tr>"
    for name in collatz_nodes:
        n = nodes[name]
        claims = "".join(
            f'<div class="claimrow"><a href="../nodes/{esc(name)}.html#{esc(c["id"].lower())}">'
            f'<code>{esc(c["id"])}</code></a> {esc(" ".join(str(c.get("summary", "")).split()))}</div>'
            for c in n["conclusions"])
        body += (f'<tr><td>{node_chip(name, nodes)}<div class="muted" style="font-size:12px">'
                 f'{esc(node_html.KIND[graph.node_kind(n)])}</div></td>'
                 f'<td>{esc(n["title"])}{claims}</td></tr>')
    body += "</table>"

    body += "<h2>Themes</h2>"
    order = [t for c in spec["columns"] for t in spec["themes"] if t.get("column") == c["key"]]
    order += [themes[k] for k in spec["base"]]
    for t in order:
        where = col_title.get(t.get("column"), "Groundwork")
        body += (f'<div class="theme" id="{esc(t["key"])}"><div class="col-tag">{esc(where)}</div>'
                 f'<h3>{esc(t["title"])}</h3><p>{esc(" ".join(t["summary"].split()))}</p>')
        if t.get("nodes"):
            body += "<p><b>Lean:</b> " + "".join(
                node_chip(n, nodes, t.get("claims") or ()) for n in t["nodes"]) + "</p>"
        body += "<p><b>Notes:</b></p><ul>"
        for s in sorted(t["sections"]):
            date = sections[s][1]
            body += f'<li>{sec_link(s, sections)}{f" <span class=muted>({esc(date)})</span>" if date else ""}</li>'
        body += "</ul>"
        mine = [x for x in scripts if set(x[2]) & set(t["sections"])]
        if mine:
            body += "<p><b>Scripts:</b></p><table><tr><th>Script</th><th>What it reproduces</th><th>Section</th></tr>"
            for name, what, secs in mine:
                body += (f'<tr><td><a href="{SCRIPTS_URL}/{esc(name)}"><code>{esc(name)}</code></a></td>'
                         f'<td>{inline(what, sections)}</td>'
                         f'<td>{", ".join(sec_link(s, sections, short=True) for s in secs)}</td></tr>')
            body += "</table>"
        body += "</div>"

    body += ('<h2 id="bridge-out">Bridge out: doors closed</h2><p class="muted">Routes followed to the end; '
             f'each says why it cannot finish the problem. From {sec_link(44, sections)}.</p><ol class="doors">'
             + "".join(f"<li>{inline(x, sections)}</li>" for x in closed) + "</ol>")
    body += ('<h2 id="open">Doors open</h2><ol class="doors">'
             + "".join(f"<li>{inline(x, sections)}</li>" for x in opened) + "</ol>")

    body += "<h2>Every section</h2><table><tr><th>#</th><th>Section</th><th>Theme</th></tr>"
    for s in sorted(sections):
        t = themes[owner[s]]
        body += (f'<tr><td>{s}</td><td><a href="{NOTES_URL}#{sections[s][2]}">'
                 f'{esc(sections[s][0])}</a></td><td><a href="#{esc(t["key"])}">{esc(t["title"])}</a></td></tr>')
    body += "</table>"

    page = f"""<!DOCTYPE html>
<!-- Generated by scripts/collatz_map.py from scripts/collatz/map.yaml. Do not edit. -->
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>The Collatz map · RNS Sieve Network</title>
<script>{wheel.THEME_JS}</script>
<style>
{wheel.theme_css()}
{node_html.PAGE_CSS}
{CSS}
</style>
</head>
<body>
<header>
  <a class="brand" href="../index.html">RNS Sieve Network</a>
  <a href="../index.html">← The wheel</a>
  <a href="{NOTES_URL}">Collatz notes</a>
  <span class="spacer"></span>
  <button id="theme" type="button"></button>
  <a href="{REPO}">Repository</a>
</header>
<main>
{body}
</main>
<script>{wheel.THEME_TOGGLE}</script>
</body>
</html>
"""
    os.makedirs(os.path.join(ROOT, "docs", "collatz"), exist_ok=True)
    open(os.path.join(ROOT, "docs", "collatz", "index.html"), "w", encoding="utf-8").write(page)
    print(f"wrote docs/collatz/index.html ({len(sections)} sections, {len(collatz_nodes)} nodes, "
          f"{len(scripts)} scripts)")


if __name__ == "__main__":
    main()
