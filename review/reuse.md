# Reuse

Does the node use what Mathlib and the network already have? Uses
`request_changes`.

- **Mathlib first.** For each new definition and each helper lemma, search
  Mathlib at the revision in `lake-manifest.json` (sparse-clone it; never guess
  a name) for the same statement under any name, up to unfolding, symmetry or
  a bridging lemma. Routine plumbing (images of finite sets, divisibility,
  casts, sums over divisors) nearly always has a named lemma.
- **The network second.** Grep `Vocabulary.lean` and every
  `Conclusions.lean` for the same object. A second definition of something
  already in `Vocabulary.lean` is a finding unless the node says why it
  differs (see correctness, "two definitions of one thing").
- **Within the node.** A private lemma restating a public one, or the same
  multi-line argument twice.
- **Outside Lean projects.** A result another Lean project has proved enters as
  an outside-source node with a link, not as a copy (README rule).

Every finding names the existing declaration, with the grep hit, and says how
to use it.

Not every hit is a defect. A version stated in the network's words, with a
consumer here, can earn its place; then it should cite the existing one under
`sources:`.

## Verdict

- `request_changes` for a duplicate of a located declaration, or for a proof
  that rebuilds what a located lemma gives.
- `approve` when the node adds new material and reuses what exists.
