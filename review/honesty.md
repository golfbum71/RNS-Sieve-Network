# Honesty: the words against the Lean

Most readers never open the Lean. They read `description:`, `summary:`,
`plain:`, `math:` and the docstrings. This angle checks that those say exactly
what the Lean says, and claim no more. It may `block`.

NODE_STANDARDS 6.1a says it plainly: "Lean checks the Lean, not this
translation." Nothing else does.

## For every claim, compare

- `math:` with the Lean statement, symbol by symbol: the same hypotheses, the
  same ranges (inclusive or not), the same quantifiers in the same order, the
  same constants. A `math:` line that drops a hypothesis, or writes `d \ge 1`
  where the Lean has `d ≠ 0` on whole numbers (fine) or on integers (not
  fine), is a finding.
- `plain:` with the Lean: does it say which quantities the reader chooses and
  which are fixed (6.1)? Does it promise more ("always", "every") than the
  hypotheses allow?
- `summary:` with the Lean, in one sentence.
- The node's `description:` and `improves:` with what the claims together
  prove.

## Overclaiming

- A conditional result named as if unconditional. A claim that assumes an open
  conjecture says so in its summary and plain line.
- A partial result named as a full one: a disproof or bound that covers only
  some cases says which (NODE_STANDARDS 2, the `GapCertificate` example).
- An open conjecture listed among the claims instead of under
  `open_inputs:` or `open_statements:`.
- Words like "proves", "solves", "settles" applied to anything the claims do
  not deliver.
- The reverse also counts: words that undersell what is proved, so a reader
  misses a real result.

## Verdict

- `block` when any of these says something the Lean does not (a missing
  hypothesis, a wrong range, a conditional result presented as
  unconditional, an open conjecture presented as proved).
- `request_changes` for imprecision that does not change the meaning, and for
  underselling.
- `approve` when every line matches its Lean statement.
