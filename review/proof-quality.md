# Proof quality

Will the proofs survive the next Mathlib update? The daily bot moves the
network to the newest Mathlib and fails when a proof breaks, so brittle
proofs cost real time. Uses `request_changes`.

- **Rename-fragile chains.** Long `rw [a, b, c, …]` chains through named
  lemmas break when Mathlib renames one. Prefer `simp`, `omega`, `grind`,
  `norm_num`, `positivity`, `linarith` where they close the goal. Short,
  clear `rw` or `simp only` steps are fine.
- **Hidden unfolding.** `show` or `change` that crosses a definition, `rfl`
  that relies on two different-looking terms being equal by unfolding, and
  `decide` on terms that only reduce by accident. Each needs a comment saying
  why, or an explicit lemma instead.
- **Kernel computation.** `decide +kernel` is allowed (`native_decide` is
  not). A large check should be split into many small theorems (one giant
  check got the build killed).
- **Length.** A main proof over about 60 lines should be split into named
  lemmas (6.4). Long only for good reason, with a roadmap comment.
- **Repetition.** The same multi-line argument twice becomes one helper.
- **Unused hypotheses** in helpers, and a `revert` nothing needs.

## Verdict

- `request_changes` for a rename-fragile chain, undocumented unfolding, an
  oversized kernel check, or a long proof with no reason.
- `approve` when the proofs are robust and readable.
