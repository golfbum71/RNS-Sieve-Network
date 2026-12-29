"""Mechanical checks of every node against docs/NODE_STANDARDS.md.

The first layer of a review (see review/README.md): it checks what a program
can, so the reviewers only judge what needs judgement. It reports; it never
edits a file and it does not stop the build.

    python3 scripts/node_lint.py                 # every node
    python3 scripts/node_lint.py --node Admissibility
    python3 scripts/node_lint.py --errors-only
    python3 scripts/node_lint.py --strict        # exit 1 on any error

Severities:
  error  a box of the NODE_STANDARDS section 5 checklist is not met
  warn   probably wrong, but a reason may exist (say it in the node)
  info   worth knowing, not a fault
"""

import argparse
import glob
import os
import re
import sys

import yaml


class _DupKeyLoader(yaml.SafeLoader):
    """Safe loader that refuses a mapping with the same key twice (YAML would
    otherwise keep only the last one, silently)."""


def _no_dup_mapping(loader, node, deep=False):
    seen = set()
    for k, _ in node.value:
        key = loader.construct_object(k, deep=deep)
        if key in seen:
            raise yaml.constructor.ConstructorError(
                None, None, f"duplicate key {key!r}", k.start_mark)
        seen.add(key)
    return yaml.SafeLoader.construct_mapping(loader, node, deep)


_DupKeyLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG, _no_dup_mapping)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NODES = os.path.join(ROOT, "RNSNetwork", "Nodes")
SOLUTIONS = os.path.join(ROOT, "RNSSolutions")
VOCAB = os.path.join(ROOT, "RNSNetwork", "Vocabulary.lean")
ASSEMBLE = os.path.join(SOLUTIONS, "Assemble.lean")
CHECKS = os.path.join(SOLUTIONS, "VocabularyChecks.lean")

MAX_PROOF_LINES = 60  # NODE_STANDARDS 6.4: "no main proof over about 60 lines"

# A top-level Lean line that starts a new item, used to find where a proof ends.
TOP = re.compile(r"^(theorem|lemma|private |protected |noncomputable |def |abbrev |instance |"
                 r"structure |inductive |class |/--|/-!|end |#|namespace |section |open |"
                 r"variable |@\[|set_option |attribute |example )")
DECL = re.compile(r"^(?:private |protected )?(?:theorem|lemma) +([^\s:(\[{]+)")
DEF = re.compile(r"^(?:noncomputable +)?(?:private +)?(?:def|abbrev) +([^\s:(\[{]+)")


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def norm(text):
    """Collapse whitespace and strip markdown emphasis, for comparing sentences."""
    text = re.sub(r"(\w)-\s*\n\s*(\w)", r"\1-\2", text or "")  # a hyphenated word split across lines
    return re.sub(r"\s+", " ", re.sub(r"[*`]", "", text)).strip()


def docstrings_before(text):
    """Map each `def` name in a Lean file to the docstring just before it."""
    out = {}
    for m in re.finditer(r"/--(.*?)-/\s*\n((?:noncomputable +)?(?:private +)?(?:def|abbrev) +([^\s:(\[{]+))",
                         text, re.S):
        out[m.group(3)] = m.group(1)
    return out


def defs_in(text):
    return [m.group(1) for line in text.splitlines() if (m := DEF.match(line))]


def undocumented_defs(text):
    lines = text.splitlines()
    bad = []
    for i, line in enumerate(lines):
        m = DEF.match(line)
        if not m:
            continue
        j = i - 1
        while j >= 0 and (lines[j].strip() == "" or lines[j].startswith("@[")):
            j -= 1
        if j < 0 or not lines[j].rstrip().endswith("-/"):
            bad.append((m.group(1), i + 1))
    return bad


def proof_lengths(text):
    """(name, first line, number of lines) for every theorem and lemma."""
    lines = text.splitlines()
    out = []
    for i, line in enumerate(lines):
        m = DECL.match(line)
        if not m:
            continue
        j = i + 1
        while j < len(lines) and not TOP.match(lines[j]):
            j += 1
        while j > i + 1 and lines[j - 1].strip() == "":
            j -= 1
        out.append((m.group(1), i + 1, j - i))
    return out


class Report:
    def __init__(self):
        self.items = []

    def add(self, node, sev, msg):
        self.items.append((node, sev, msg))


def lint_node(name, data, ctx, rep):
    node = data.get("node") or {}
    status = node.get("status", "")
    concl_path = os.path.join(NODES, name, "Conclusions.lean")
    concl = read(concl_path) if os.path.exists(concl_path) else ""
    claims = data.get("conclusions") or []

    # Section 2: a note on what the node is.
    if not str(node.get("description") or "").strip():
        rep.add(name, "error", "no description: (NODE_STANDARDS 2)")

    if status == "planned" or not claims:
        if status == "planned" and data.get("planned") and "rests_on" not in data["planned"]:
            rep.add(name, "warn", "planned node has no planned: rests_on: list (NODE_STANDARDS 1)")
        return

    if not concl:
        rep.add(name, "error", "has conclusions but no Conclusions.lean")
        return

    docs = docstrings_before(concl)
    concl_defs = set(defs_in(concl))
    claim_ids = {c.get("id") for c in claims}

    if not str(node.get("key_step") or "").strip():
        rep.add(name, "error", "no key_step: (NODE_STANDARDS 6.4)")
    if not data.get("history"):
        rep.add(name, "error", "no history: (NODE_STANDARDS 6.8)")

    imported_nodes = set()
    for c in claims:
        cid = c.get("id", "?")
        where = f"claim {cid}"
        for field, rule in (("summary", "2"), ("plain", "6.1"), ("math", "6.1a")):
            if not str(c.get(field) or "").strip():
                rep.add(name, "error", f"{where}: no {field}: (NODE_STANDARDS {rule})")
        if cid not in concl_defs:
            rep.add(name, "error", f"{where}: no `def {cid}` in Conclusions.lean")
        doc = docs.get(cid)
        if doc is None:
            rep.add(name, "error", f"{where}: def has no docstring (NODE_STANDARDS 6.2)")
        else:
            m = re.search(r"In plain words:(.*?)(?:\n\s*\n|\*\*|$)", doc, re.S)
            if not m:
                rep.add(name, "error", f"{where}: docstring has no 'In plain words:' line (NODE_STANDARDS 6.1)")
            elif c.get("plain") and norm(m.group(1)) != norm(c["plain"]):
                rep.add(name, "warn", f"{where}: 'In plain words:' differs from plain: in formalization.yaml")

        # Justification: the proof exists where the metadata says.
        for j in c.get("justifications") or []:
            if re.search(r"axioms\s+only,\s+\d{4}-\d\d-\d\d", str(j.get("note", ""))):
                rep.add(name, "warn", f"{where}: proof note carries a build date; every push is built and axiom-checked, and the date goes stale")
            sol, decl = j.get("solution"), j.get("declaration")
            if not sol or not decl:
                continue
            sol_path = os.path.join(ROOT, sol.split(" ")[0])
            if not os.path.exists(sol_path):
                rep.add(name, "error", f"{where}: solution file {sol} not found")
                continue
            short = decl.split(".")[-1]
            if not re.search(rf"^(?:private +)?(?:theorem|lemma) +(?:\S*\.)?{re.escape(short)}\b",
                             read(sol_path), re.M) and short not in ctx["assemble"]:
                rep.add(name, "error", f"{where}: {decl} not found in {sol} or Assemble.lean")

        # Arrows: every hypothesis of the claim's step is an imports: entry or an open input,
        # and the step is joined to its inputs when all of them are proved.
        imports = []
        for imp in c.get("imports") or []:
            parts = str(imp).split(".")
            if len(parts) < 3:
                rep.add(name, "warn", f"{where}: import '{imp}' is not of the form Node.vN.claim")
                continue
            imports.append((parts[0], parts[-1]))
            imported_nodes.add(parts[0])
        opens = set(c.get("open_inputs") or []) | set(c.get("cited_inputs") or [])
        all_imports = list(imports)
        # The step to read is the designated justification's declaration (a node may keep an older
        # route for the record); fall back to `<claim>_step`.
        designated = next((j for j in c.get("justifications") or [] if j.get("id") == c.get("designated")), {})
        step_name = str(designated.get("declaration") or "").split(".")[-1] or f"{cid}_step"
        step = ctx["step_hyps"](name, step_name) if step_name.endswith("_step") else ctx["step_hyps"](name, f"{cid}_step")
        if step is not None:
            hyps = {ctx["resolve"](name, t, imports) for t in step}
            hyps.discard(None)
            for other, oclaim in sorted(hyps):
                # Another node's result must be an arrow; a step from the node's own claims need not be.
                if other == name or (other, oclaim) in imports or oclaim in opens or ctx["is_open"](other, oclaim):
                    continue
                rep.add(name, "error", f"{where}: {step_name} assumes {other}.{oclaim}, which is not an "
                                       f"imports: entry, an open input or a cited input, so the graph has no arrow for it (NODE_STANDARDS 1)")
            own_proof = read(os.path.join(SOLUTIONS, f"{name}.lean"))
            for other, oclaim in imports:
                # Within one node a step may call the node's own proved claim directly.
                if other == name and re.search(rf"\b{re.escape(oclaim)}_holds\b", own_proof):
                    hyps.add((other, oclaim))
                    continue
                if (other, oclaim) not in hyps:
                    rep.add(name, "warn", f"{where}: imports {other}.{oclaim} but {step_name} does not assume it "
                                          f"(an arrow with no hypothesis behind it)")
            # The Assemble check below uses only arrows from other nodes that the step really assumes.
            imports = [i for i in imports if i in hyps and i[0] != name]
        if all_imports and not ctx["has_holds"](name, cid) and f"{cid}_step" not in ctx["assemble"]:
            unproved = [f"{o}.{k}" for o, k in all_imports if not ctx["has_holds"](o, k)]
            if unproved:
                rep.add(name, "info", f"{where}: not joined yet; it rests on {', '.join(unproved)}, with no "
                                      f"unconditional proof yet (an outside or open claim upstream)")
            else:
                rep.add(name, "error", f"{where}: every input is proved, but no {cid}_holds joins "
                                       f"{cid}_step to them in Assemble.lean or the proof file (NODE_STANDARDS 1)")
        else:
            block = ctx["assemble_blocks"].get(f"RNS.{name}.{cid}_holds")
            for other, oclaim in imports if block else []:
                if f"{oclaim}_holds" not in block and f"{other}.{oclaim}" not in block:
                    rep.add(name, "error", f"{where}: Assemble.lean line for {cid} does not use {other}.{oclaim}")

        # Cited inputs: published theorems not yet formalized, each written out under
        # cited_statements with a source to check (NODE_STANDARDS 1).
        cited_ids = {o.get("id"): o for o in data.get("cited_statements") or []}
        for ci in c.get("cited_inputs") or []:
            if ci in claim_ids:
                rep.add(name, "error", f"{where}: cited input {ci} is also listed as a claim")
            elif ci not in cited_ids:
                rep.add(name, "error", f"{where}: cited input {ci} has no cited_statements entry")
            elif not (cited_ids[ci].get("source") or {}).get("url"):
                rep.add(name, "error", f"{where}: cited statement {ci} has no source url")
            if ci in (c.get("open_inputs") or []):
                rep.add(name, "error", f"{where}: {ci} is listed both as open and as cited")

        # Open conjectures are hypotheses, never claims.
        for oi in c.get("open_inputs") or []:
            if oi in claim_ids:
                rep.add(name, "error", f"{where}: open input {oi} is also listed as a claim")
            elif oi not in concl_defs and not any(oi in read(p) for p in ctx["all_conclusions"]):
                rep.add(name, "warn", f"{where}: open input {oi} is not a def in any Conclusions.lean")

    # The proof file imports claims only, and each claims file it imports is an arrow or related.
    related = {r.get("node") for r in data.get("related") or []}
    sol_path = os.path.join(SOLUTIONS, f"{name}.lean")
    if os.path.exists(sol_path):
        sol = read(sol_path)
        for m in re.finditer(r"^import RNSSolutions\.(\S+)", sol, re.M):
            # Shared routine facts (RNSSolutions/Shared) are not a node's proof and may be imported.
            if not m.group(1).startswith(name + ".") and not m.group(1).startswith("Shared."):
                rep.add(name, "error", f"proof file imports another node's proof RNSSolutions.{m.group(1)} (NODE_STANDARDS 1)")
        for m in re.finditer(r"^import RNSNetwork\.Nodes\.(\w+)\.Conclusions", sol, re.M):
            other = m.group(1)
            if other != name and other not in imported_nodes and other not in related:
                rep.add(name, "warn", f"proof file imports {other}'s claims but {other} is neither an imports: entry nor related:")
        if "native_decide" in re.sub(r"--.*|/-.*?-/", "", sol, flags=re.S):
            rep.add(name, "error", "native_decide used (rns-github skill, rule 2)")
        if re.search(r"built\s+clean", sol, re.I):
            rep.add(name, "warn", "proof file carries a build date ('built clean ...'); build status belongs in formalization.yaml")
        lines = sol.splitlines()
        for i, line in enumerate(lines):
            if "maxHeartbeats" in line and "--" not in line and not (i and lines[i - 1].lstrip().startswith("--")):
                rep.add(name, "warn", f"{name}.lean:{i + 1}: maxHeartbeats with no comment saying why (NODE_STANDARDS 6.5)")
        for pname, line, n in proof_lengths(sol):
            if n > MAX_PROOF_LINES:
                rep.add(name, "warn", f"{name}.lean:{line}: {pname} is {n} lines (over {MAX_PROOF_LINES}, NODE_STANDARDS 6.4)")
    else:
        rep.add(name, "info", "no RNSSolutions/<Node>.lean (proof lives elsewhere or claims are cited)")

    for d, line in undocumented_defs(concl):
        rep.add(name, "error", f"Conclusions.lean:{line}: def {d} has no docstring (NODE_STANDARDS 6.2)")

    # Section 3: sources.
    sources = data.get("sources") or []
    own = lambda s: "Fischer" in str(s.get("authors", "")) or str(s.get("type")) == "lean-file"
    for s in sources:
        if not s.get("relationship"):
            rep.add(name, "error", f"source '{str(s.get('title'))[:60]}' has no relationship: (NODE_STANDARDS 3)")
        if not own(s) and not s.get("url"):
            rep.add(name, "warn", f"source '{str(s.get('title'))[:60]}' has no url: (NODE_STANDARDS 3)")
    if not [s for s in sources if not own(s)] and "original" not in str(node.get("description", "")).lower():
        rep.add(name, "warn", "no outside source and the description does not say the work is original (NODE_STANDARDS 3)")

    # Section 1: a node with no arrows in or out needs a related: entry, or a
    # description saying that it stands alone and why.
    stands_alone = "stands alone" in " ".join(str(node.get("description", "")).lower().split())
    if not imported_nodes and name not in ctx["imported_by"] and not related and not stands_alone:
        rep.add(name, "error", "no arrow in or out, no related: entry, and the description does not say it stands alone (NODE_STANDARDS 1)")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--node", help="lint only this node")
    ap.add_argument("--errors-only", action="store_true")
    ap.add_argument("--strict", action="store_true", help="exit 1 if any error is found")
    args = ap.parse_args()

    assemble = read(ASSEMBLE)
    blocks = {}
    for m in re.finditer(r"^theorem +(\S+)(.*?)(?=^/--|^theorem |^#print|\Z)", assemble, re.S | re.M):
        blocks[m.group(1)] = m.group(2)

    metas = {}
    for f in sorted(glob.glob(os.path.join(NODES, "*", "formalization.yaml"))):
        n = os.path.basename(os.path.dirname(f))
        try:
            metas[n] = yaml.load(read(f), Loader=_DupKeyLoader) or {}
        except yaml.YAMLError as e:
            metas[n] = None
            print(f"{n}: error: formalization.yaml does not parse: {str(e).splitlines()[0]}")

    imported_by = set()
    for d in metas.values():
        for c in (d or {}).get("conclusions") or []:
            for imp in c.get("imports") or []:
                imported_by.add(str(imp).split(".")[0])

    def step_hyps(node, claim):
        """Types of the hypotheses of `claim_step` in the node's proof file, or None if no step."""
        sol = os.path.join(SOLUTIONS, f"{node}.lean")
        if not os.path.exists(sol):
            return None
        step = claim if claim.endswith("_step") else f"{claim}_step"
        m = re.search(rf"^theorem +{re.escape(step)}\b(.*?):=", read(sol), re.M | re.S)
        if not m:
            return None
        return re.findall(r"\(\s*\w+\s*:\s*([A-Za-z_][\w.]*)\s*\)", m.group(1))

    claim_defs = {}
    for n in metas:
        cp = os.path.join(NODES, n, "Conclusions.lean")
        claim_defs[n] = set(defs_in(read(cp))) if os.path.exists(cp) else set()

    def resolve(node, typ, listed):
        """The (node, claim) a hypothesis type names. A bare name (the proof opened a namespace) is
        matched first against the claim's own imports: entries, then the node's own claims, then a
        name unique across the network. None for a type that is not any node's claim."""
        bits = typ.split(".")
        if bits[0] == "RNS":
            bits = bits[1:]
        if len(bits) == 2 and bits[0] in claim_defs:
            return (bits[0], bits[1])
        if len(bits) != 1:
            return None
        claim = bits[0]
        for other, oclaim in listed:
            if oclaim == claim:
                return (other, claim)
        if claim in claim_defs.get(node, set()):
            return (node, claim)
        hits = [o for o, ds in claim_defs.items() if claim in ds]
        return (hits[0], claim) if len(hits) == 1 else None

    def is_open(node, claim):
        """True when the claim is listed as an open input or open statement somewhere in the node."""
        d = metas.get(node) or {}
        names = {o.get("id") for o in d.get("open_statements") or []}
        names |= {o.get("id") for o in d.get("cited_statements") or []}
        for c in d.get("conclusions") or []:
            names |= set(c.get("open_inputs") or []) | set(c.get("cited_inputs") or [])
        return claim in names

    def has_holds(node, claim):
        """True when the claim has an unconditional proof: its _holds in Assemble or its proof file."""
        if f"RNS.{node}.{claim}_holds" in blocks:
            return True
        sol = os.path.join(SOLUTIONS, f"{node}.lean")
        return os.path.exists(sol) and re.search(rf"^theorem +{re.escape(claim)}_holds\b", read(sol), re.M) is not None

    ctx = {"resolve": resolve, "has_holds": has_holds, "step_hyps": step_hyps, "is_open": is_open, "assemble": assemble, "assemble_blocks": blocks, "imported_by": imported_by,
           "all_conclusions": glob.glob(os.path.join(NODES, "*", "Conclusions.lean"))}
    rep = Report()
    for n, d in metas.items():
        if d is None or (args.node and n != args.node):
            continue
        lint_node(n, d, ctx, rep)

    # Shared definitions: documented, and pinned down by checks (NODE_STANDARDS 6.2, 6.9).
    if not args.node:
        vocab = read(VOCAB)
        for d, line in undocumented_defs(vocab):
            rep.add("Vocabulary", "error", f"Vocabulary.lean:{line}: def {d} has no docstring (NODE_STANDARDS 6.2)")
        checks = read(CHECKS) if os.path.exists(CHECKS) else ""
        unchecked = [d for d in defs_in(vocab) if not re.search(rf"\b{re.escape(d)}\b", checks)]
        if unchecked:
            rep.add("Vocabulary", "info",
                    f"{len(unchecked)} of {len(defs_in(vocab))} shared definitions have no checks yet "
                    f"(NODE_STANDARDS 6.9): {', '.join(unchecked[:12])}{' …' if len(unchecked) > 12 else ''}")

    order = {"error": 0, "warn": 1, "info": 2}
    shown = [i for i in rep.items if not (args.errors_only and i[1] != "error")]
    for n, sev, msg in sorted(shown, key=lambda i: (i[0], order[i[1]])):
        print(f"{n}: {sev}: {msg}")
    counts = {s: sum(1 for i in rep.items if i[1] == s) for s in order}
    checked = 1 if args.node else len([d for d in metas.values() if d is not None])
    print(f"\n{checked} node(s) checked: {counts['error']} errors, {counts['warn']} warnings, {counts['info']} notes")
    sys.exit(1 if args.strict and counts["error"] else 0)


if __name__ == "__main__":
    main()
