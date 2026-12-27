# Node standards — what every node must show

A reader who clicks a node on [`GRAPH.md`](../GRAPH.md) should see, before
opening any Lean, what the node is, what it adds to the nodes it builds on,
and where the mathematics comes from. These rules apply to every node, new or
existing. Node pages under [`docs/nodes/`](nodes/README.md) are generated from
each node's `formalization.yaml` by `python scripts/graph.py`, so every rule
below is met by filling in the metadata, never by editing a generated page.

## 1. Arrows: when one node leads to another, the graph shows it

- If a claim uses another node's result, the proof must take that result as a
  named hypothesis (a `…_step` theorem), the claim's `imports:` must list it,
  and `RNSSolutions/Assemble.lean` must join the two. That is what draws the
  arrow; nothing else does.
- Do not re-prove another node's result inside a proof file to avoid the
  arrow. If a node re-derives something another node already proves, either
  switch to importing it or say in the node's notes why it stands alone.
- Routine facts that several proofs need and that are not anyone's result
  (growth of N over a power of log N, a count growing without bound making a
  set infinite) live once in `RNSSolutions/Shared/` and are imported from
  there. That folder holds no claims and draws no arrows; a proof file may
  import it, and no other proof file.
- A node that is related to another in content (same objects, a sharper or
  more special statement, the other side of the same definition) but does not
  take its result as a hypothesis lists it under `related:` in its
  `formalization.yaml`, each entry with a `node:` and a `note:` saying how.
  These show on the node page as "Related nodes", never as arrows: an arrow
  always means a hypothesis Lean checked. A node with no arrows in or out must
  have at least one `related:` entry or say in its description why it stands
  alone.
- For planned nodes, `planned: rests_on:` lists the nodes it will rest on, so
  the dashed arrows are right before any Lean exists.
- **Proved, not formalized.** A claim may assume three kinds of input, and
  each is marked so the wheel shows how much rests on Lean alone:
  - another node's claim: an arrow (`imports:`), as above;
  - an open conjecture: `open_inputs:` (amber; never claimed);
  - a published theorem that is proved but not yet in Lean: `cited_inputs:`.
    Each cited input is a `def … : Prop` in `Conclusions.lean`, written out
    under the node's `cited_statements:` with an `id:`, a `summary:`,
    optionally `math:`, and a `source:` (`title`, `url`, `locator`). The lint
    refuses a cited input with no entry or no source url, and one listed as
    both open and cited.
  A whole published result the network uses in several places is better as
  its own cited node (`kind: literature`), so that it gets arrows. Either way
  the graph works out, claim by claim, everything proved but not formalized
  that a claim rests on, through every arrow upstream. A built node with no
  open inputs that rests on such a result is shown as "Proved in Lean from
  published results not yet formalized" (green with a blue ring), not as
  "Proved in Lean"; its page lists exactly which results it rests on. When one
  of those results is formalized (here or in an outside project), switching it
  to a proof turns every node downstream back to plain green.

## 2. A note on what the node is and what it does

- `node: description:` — two to five plain sentences: what the node proves,
  in the network's words (wheels, survivors, cycle, ceiling), and the standard
  name of the result where there is one. It heads the "Explanation"
  section, below the formulas.
- Each claim's `summary:` — one sentence saying what that claim states, so the
  reader knows what the Lean `def` beside it means before reading it.
- **What is new over the node it builds on.** When a node rests on, sharpens
  or specializes an earlier node, an `improves:` line under `node:` in its
  `formalization.yaml` says what it adds (shown on the page as "What it
  adds"): a stronger
  bound, a general case of a special one, a new direction (backward runs, the
  other column), a certificate where there was only a statement. Skip this
  only when the description already makes it obvious.
- An open statement a node writes out exactly (a `def … : Prop` in
  `Conclusions.lean` that is never claimed, such as a conjecture its claims
  are proved equivalent to) is listed under `open_statements:` in
  `formalization.yaml`, each entry with an `id:` (the `def` name) and a
  one-sentence `summary:`. The node page then prints it, Lean included, under
  "Open statements (stated, never claimed)". An open conjecture a claim
  assumes as a hypothesis still goes under that claim's `open_inputs:`.
- If a claim is a disproof or settles only part of a conjecture, the summary
  says exactly which part (for example `GapCertificate` refutes Erdős's guess
  for the wheels up to 13, not his "large enough cycles" form).

## 3. Links to the source when the work is not original

- Every result that is not new to this project lists its published source
  under `sources:` with a `url:` and a `relationship:` saying how the node
  relates to it (proves it, restates it, follows its proof, records its
  data, states the conjecture it refutes).
- This includes standard textbook facts (the Chinese Remainder Theorem,
  periodicity of residues): cite a standard reference rather than leaving the
  list empty.
- Results taken from another Lean project are outside-source nodes and link
  to that project's proof.
- Original work says so in its description, so a missing source list reads as
  "new here", not as "forgot to cite".

## 4. The reader's path to the Lean

Each generated node page already gives, mathematics first: status, notation,
each claim with its summary, formula and Lean statement, what each claim rests
on (with links) and where its proof lives; then the explanation, published
sources, which nodes use it, and the node's files. Keep the metadata complete enough that this page answers
"what will I find in the Lean code?" without opening it.

## 5. Checklist before marking a node built

- [ ] `description:` says what the node is, in plain words, and names the
      classical result if there is one.
- [ ] Every claim has a one-sentence `summary:`.
- [ ] What it adds over the node it builds on is stated, if not obvious.
- [ ] Every input from another node is an `imports:` entry and a line in
      `Assemble.lean` (so the arrow is drawn); content links without a
      hypothesis are `related:` entries.
- [ ] Sources with links for anything not original; original work says so.
- [ ] `python scripts/graph.py` rerun; the node page reads correctly.
- [ ] Every claim has a `plain:` line, repeated as `In plain words:` in its
      docstring, saying which quantities are chosen and which are fixed.
- [ ] Every `def` has a docstring; helper names say what they are.
- [ ] `key_step:` names the lemma the argument turns on; `history:` filled.
- [ ] No main proof over about 60 lines; each opens with a roadmap comment.
- [ ] Constants and `maxHeartbeats` lines say why; routine lemmas say
      **Routine**.
- [ ] Nearly every proof step has a comment in words.
- [ ] Every new shared definition has checks in
      `RNSSolutions/VocabularyChecks.lean` (6.9).
- [ ] `python3 scripts/node_lint.py --node <Node>` reports no errors, and
      the review in `review/` has been run (see `review/README.md`).
- [ ] Built clean on GitHub with only the standard three axioms.

## 6. Readable by a person, not only by Lean

Lean checks that a proof is right; it does not make the proof understandable.
When Terry Tao and Thomas Bloom recorded themselves reading AI-written papers
(December 2026), neither read the Lean. What slowed them down was the
mathematics as written: notation they lost track of, related objects with
unrelated names, constants with no stated origin, quantities they mistook for
free choices, and no record of how the argument was found. What helped was a
key step named up front, a picture, and knowing which steps were routine.
These rules carry those lessons into the network.

### 6.1 Plain-words statement of every claim

- Each claim has a `plain:` line in `formalization.yaml`: what the claim says
  in everyday language, as you would say it to someone who has never seen the
  network. No Lean names, no algebra letters; say "the wheel", "the cycle",
  "the number of offsets", not `p`, `M`, `T.card`.
- The same sentence opens the claim's docstring in `Conclusions.lean` as a
  line starting `In plain words:`. The node page shows it first, above the
  `summary:`, the mathematical notation and the Lean.
- The plain statement says which quantities the reader is free to pick and
  which are fixed by the construction ("for any pattern you choose", "a
  constant that depends only on the number of forms"). A defined quantity is
  never written as if it were a free choice.

### 6.1a Mathematical notation of every claim

- Each claim has a `math:` line in `formalization.yaml`: the Lean statement in
  ordinary mathematical notation, in LaTeX between `$...$` or `$$...$$`. It
  says exactly what the Lean says, with the same hypotheses and ranges.
- Letters used by more than one claim are defined once, under `notation:` in
  the `node:` block.
- Write both as block text (`math: |`) so backslashes and colons are safe.
- Lean checks the Lean, not this translation; the Lean statement is the
  official one.

### 6.2 Every term the claim uses is one click away

- `graph.py` lists, under each claim on its node page, the terms from
  `Vocabulary.lean` and from other nodes' `Conclusions.lean` that the Lean
  statement uses, each with its docstring's first sentence and a link. Nothing
  needs to be done by hand except giving every `def` a docstring.
- Every `def` in `Vocabulary.lean` and in any `Conclusions.lean` has a
  docstring whose first sentence says what the object is in words.

### 6.3 Related objects have related names

- Objects that play the same role get names that show it: a term and the
  larger term that replaces it are `selberg_term` and `selberg_term_bound`,
  not `gw` and `kw`.
- Two- and three-letter names are allowed only for bound variables inside a
  proof. A helper `def` or `lemma` name says what it is.
- A claim name in `Conclusions.lean` changes only to meet these standards
  (for example a name that misreads what the claim assumes), never to change
  what the claim says, and every reference (other nodes, Assemble, the yaml)
  changes in the same commit, with no alias left behind.

### 6.4 Main proofs are short and say where they end up

- A proof longer than about 60 lines is split: the steps become named lemmas
  with docstrings, and the main theorem is a short chain of them.
- The first comment inside a main proof says where the proof ends up and in
  what order it gets there ("Roadmap: ..."), so a reader can start from the
  last step and work backward, which is how experienced readers read.
- Every node names its key step under `key_step:` in `formalization.yaml`:
  the lemma the argument turns on and one sentence on why it matters. Once
  that step is understood, the rest should read as routine.

### 6.5 Every constant says where it comes from

- When a proof picks a constant, a starting point or a cut-off, a comment at
  that line says which later step needs it ("chosen so that the error from the
  last step is at most half the main term").
- `set_option maxHeartbeats` carries a comment saying which step is slow and
  why.

### 6.6 Routine steps are marked as routine

- Lemmas that are pure bookkeeping (casts between whole numbers and reals,
  rearranging a sum, an algebraic identity) say so in their docstring with
  the word **Routine**, so a reader can skip them knowing Lean has checked
  them. The lemmas that carry the argument say **Key** or **Step**.

### 6.7 Comments on nearly every step

- Inside every proof, a short comment in words sits above each step that does
  real work: what is being shown and why it is needed. A reader who skips all
  the Lean and reads only the comments should be able to follow the argument.
- Comments describe quantities in words. If a Lean letter is unavoidable, the
  comment says what it stands for.
- Comments say what the step does, not how the tactic works; "close the
  inequality with the two bounds above" rather than "nlinarith".

### 6.8 Pictures and history

- `picture:` in `formalization.yaml` (optional) links a figure on the wheel
  site that shows the key step. Leave it empty rather than linking a figure
  that does not show the argument.
- `history:` in `formalization.yaml` records how the node was found and built:
  the first build, changes of approach, dead ends, and fixes that taught
  something. Final write-ups hide the backtracking; this keeps it.

### 6.9 Checks pin down every definition

- Lean checks that a proof follows from a definition, not that the
  definition says what was meant. A shared definition that is slightly wrong
  builds cleanly and passes the error on to every node that uses it.
- Every definition in `Vocabulary.lean` that claims depend on has checks in
  `RNSSolutions/VocabularyChecks.lean`: small cases worked out exactly and
  proved in Lean, each chosen to fail for a specific wrong version of the
  definition. Its docstring starts with **Check** and names that version
  ("a definition that counted the offsets instead of the positions they
  land on would give 2").
- Good checks are the edge cases (the empty pattern, a spacing of 0, the two
  ends of a range), a case where two plausible definitions disagree, and a
  case that ties the definition to a known value (the twin pattern's factor 2
  at the wheel of size 2).
- When the same object is defined twice (once in the network's words and once
  copied word for word from Tau Ceti, PNT+ or Mathlib, or once in the
  Vocabulary and once inside a node), `RNSSolutions/DefinitionLinks.lean`
  proves the two agree, says where they part if they do, and is the place to
  add the next such link. A new node that brings in a second spelling of an
  existing object adds its link there in the same change.
- A check that needs a node's result takes it as a named hypothesis, as the
  proof files do; the checks file imports claims only. It is not a node and
  draws no arrows.
- Adapted from the "Checks" blocks in the Tau Ceti roadmaps
  (`rdeager/TauCetiRoadmap`).

## Where the network stands

**Audit of 2026-11-05, after fixes:** all 54 nodes have a description, at
least one published source, and either an arrow or a `related:` entry. No
proof uses another node's claims without an arrow.

What was fixed that day:

- **19 nodes had no arrows in or out.** None of them takes another node's
  result as a hypothesis, so no arrow was added; each now lists its related
  nodes with a note on how (for example `KanoldBound` → `BlockingRuns`,
  `LongGaps` → `BlockingRuns`, `InadmissibleOccurrences` → `Admissibility`).
  `ColumnAction` and `ColumnStructure` state the same column fact in two
  forms, each proved in three lines; they are cross-referenced rather than
  joined. `LongGaps` should gain a real arrow from `BlockingRuns` once the
  outside result is cited.
- **15 nodes had no published source.** Standard facts now cite a reference
  (Wikipedia or the classical paper); the three outside-source nodes now list
  their Lean project. `SophieGermainWheel`'s source states the facts modulo 3
  and modulo 20, and its entry says so.
- **`DirichletColumns` had no description;** it has one.
- **`graph.py`** now prints `improves:` as "What it adds" and `related:` as a
  "Related nodes" section on each node page.

Re-run the audit after adding a node: every node needs a description, a
source unless original, and an arrow or a related entry.
