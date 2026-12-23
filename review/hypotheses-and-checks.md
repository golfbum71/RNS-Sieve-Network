# Hypotheses and checks

Is every hypothesis needed, and is every new definition pinned down? Uses
`request_changes`. Adapted from check Q3 of the Tau Ceti quality pass.

## Hypotheses

Take each claim and each of its hypotheses. Assume each removable until shown
otherwise. Each ends in one of three states:

- **dropped** — the claim holds without it;
- **derived** — it follows from the others;
- **kept** — with a counterexample: a case where the claim fails without it.

A kept hypothesis with no counterexample is a finding. The counterexample
belongs in the claim's docstring or, better, as a check in
`RNSSolutions/VocabularyChecks.lean` (example: `ap_offsets_admissible_iff`
keeps "spacing not zero"; `ap_offsets_zero_spacing_collapses` shows why).

Lean's conventions can make a hypothesis formally removable while it is
still needed for the claim to mean anything: subtraction on whole numbers stops
at 0, division by 0 gives 0, and an infinite product that does not converge is
given the value 1. A hypothesis kept for that reason is fine; the docstring
says which convention it guards against. Example:
`SingularSeries.hardy_littlewood_constant_pos` keeps "the pattern is
nonempty", because for the empty pattern the factor's exponent `T.card - 1`
stops at 0, the product diverges, and its value is the junk value 1.

A threshold such as "from 5184 to the 8th on" is a hypothesis too. Say where
it comes from (NODE_STANDARDS 6.5) and whether a smaller one is known to fail
or only unproved.

## Checks (NODE_STANDARDS 6.9)

- Every new definition in `Vocabulary.lean` that claims use has checks in
  `RNSSolutions/VocabularyChecks.lean`, each naming the wrong version it rules
  out.
- Good checks: the edge cases, a case where two plausible definitions
  disagree, and a case tied to a known value.
- A node-local definition that other nodes use is held to the same rule.

## Verdict

- `request_changes` for a kept hypothesis with no reason, or a new definition
  with no checks.
- `approve` when each hypothesis is accounted for and each new definition is
  pinned down.
