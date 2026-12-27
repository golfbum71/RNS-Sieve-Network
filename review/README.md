# Review rubrics for RNS-Sieve-Network

A green build says the proofs are correct. It does not say that a claim states
what the node says it states, that its plain-words line matches the Lean, or
that the work belongs in the network. This folder is the second layer: one
rubric per question, applied to a node (new, changed or existing) by a
reviewer that did not write it.

Adapted from the Tau Ceti review rubrics
([`TauCetiProject/TauCetiReview/rubrics`](https://github.com/TauCetiProject/TauCetiReview/tree/main/rubrics)),
changed where this network's rules differ from Tau Ceti's (see below).

## Two layers

1. **Mechanical** — `python3 scripts/node_lint.py` checks everything a program
   can: metadata fields present, `In plain words:` docstrings matching
   `plain:`, arrows backed by `imports:` and `Assemble.lean`, proof lengths,
   `native_decide`, and so on. Run it first. Reviewers do not repeat it, and do
   not repeat what CI checks (the build, `sorry`, the axiom report).
2. **Judgement** — the rubrics below. Each is read together with
   [`_common.md`](_common.md), the shared protocol.

## The angles

In review order. The first three can block; a block stops the review there,
because the later angles would be judging a node whose statement is wrong.

| Rubric | Question | Can block? |
| --- | --- | --- |
| [`correctness`](correctness.md) | Do the claims and definitions state the intended mathematics? | yes |
| [`honesty`](honesty.md) | Do the words (summary, plain, math, description) say exactly what the Lean says, and no more? | yes |
| [`arrows`](arrows.md) | Is every use of another node's result an arrow, and nothing re-proved? | yes |
| [`reuse`](reuse.md) | Does it use Mathlib and existing nodes instead of rebuilding them? | no |
| [`rns-core`](rns-core.md) | Does it build on the RNS and lead somewhere from it? | no — flags for Geo |
| [`attribution`](attribution.md) | Are its sources credited, exactly? | no |
| [`hypotheses-and-checks`](hypotheses-and-checks.md) | Is every hypothesis needed, and is every new definition pinned down? | no |
| [`readability`](readability.md) | Can a person follow it without reading the Lean? | no |
| [`proof-quality`](proof-quality.md) | Will the proofs survive the daily Mathlib update? | no |

## Where these differ from Tau Ceti's

- **Named hypotheses are the design here.** A node takes another node's claim
  as a named hypothesis (`…_step`) and `Assemble.lean` joins them. Tau Ceti
  blocks a PR that assumes a missing prerequisite; here that is only a fault
  when the assumed statement is not another node's claim or a listed open
  conjecture.
- **A claim name changes only to meet the standards** (NODE_STANDARDS 6.3),
  never to change what the claim says; every reference changes in the same
  commit and no alias is kept.
- **No roadmap.** Tau Ceti's scope angle asks whether a PR advances a roadmap
  target. The question here is the network's fixed rule: RNS at the core. That
  angle flags; the decision is Geo's.
- **The words are part of the claim.** Every claim carries `summary:`,
  `plain:` and `math:`, read by people who never open the Lean. Checking those
  against the Lean is an angle of its own (`honesty`); Tau Ceti has no
  equivalent.
- **Left out:** Tau Ceti's `api-design`, `placement`, `naming` and
  `quality-pass` angles. The network's layout is fixed, nothing outside it
  consumes its declarations as a library, and there is no PR template to
  report against. Their useful parts (names that describe conclusions, the
  hypothesis check) are folded into `readability` and
  `hypotheses-and-checks`.

## How a review is run

See the rns-github skill, section 10. In short: run the lint, read the node's
`formalization.yaml`, `Conclusions.lean`, proof file and `Assemble.lean`
lines, then apply each rubric in order and report each angle's verdict and
findings to Geo. Fixes go on a branch like any other change.
