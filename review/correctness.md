# Correctness

Green proofs can state the wrong theorem. This angle asks whether each claim
and definition captures the intended mathematics. It may `block`.

Try to break every claim and definition. Approve only after trying and
failing.

## What to hunt for

- **Mis-statement.** Quantifiers, the direction of an implication, `<` against
  `≤`, ranges (`Finset.range N` stops below `N`; `Finset.Icc 1 N` includes
  both ends), truncated subtraction on whole numbers, division by zero
  (Lean gives 0), an infinite product or sum that does not converge (Lean
  gives 1 or 0), casts between whole numbers and reals.
- **Edge cases.** The empty pattern, a spacing or bound of 0, the wheels at 2
  and 3, a length of 0 or 1, a pattern containing a repeated offset.
- **Content moved into hypotheses.** A claim whose hypothesis already says
  most of the conclusion, or a `…_step` hypothesis that is not another node's
  claim and not a listed open conjecture (an open conjecture belongs under
  `open_inputs:`).
- **Vacuity.** A claim that is true for a trivial reason (an impossible
  hypothesis, an empty range, a definition equal to `True`). Simple and true
  is fine; empty is not.
- **An unexercised definition.** A new `Prop`-valued definition with neither a
  claim that uses it nor a case where it holds non-trivially. Until one exists
  nobody can tell whether it is right; ask for a check in
  `RNSSolutions/VocabularyChecks.lean` (NODE_STANDARDS 6.9).
- **Two definitions of one thing.** A node that defines its own version of an
  object already in `Vocabulary.lean` or another node, with a different range
  or convention (for example a count that includes the bound where the shared
  one stops below it). Either reuse the shared one or record the difference
  with a check.
- **A cited result stated wrongly.** For a claim that cites a published
  result (`justifications:` of kind paper), compare the Lean statement with
  the source's: same hypotheses, same constant, same range.

## Verdict

- `block` for a claim or definition that states something other than intended,
  is vacuous, or rests on an assumption that is neither a node's claim nor a
  listed open conjecture. Name the statement, the mismatch and the test that
  shows it.
- `request_changes` for an unexercised definition or an unrecorded difference
  between two versions of one object.
- `approve` only after trying to break every claim and definition.
