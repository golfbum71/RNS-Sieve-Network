/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import RNSNetwork.Vocabulary

/-!
# HardyLittlewood — the conjecture, and what it would give

The Hardy–Littlewood prime k-tuple conjecture says that the count of starting
numbers below a bound that make every member of an admissible offset pattern
prime grows like the Hardy–Littlewood constant times the bound divided by its
logarithm raised to the number of offsets.

**The conjecture is open.** It is stated below precisely, and never claimed:
it appears only as the hypothesis of the one claim this node makes, that the
conjecture for the twin pattern would give infinitely many twin primes.

Proof: `RNSSolutions/HardyLittlewood.lean`, which assumes
`SingularSeries.hardy_littlewood_constant_pos` and
`Admissibility.zero_two_admissible`. Metadata: `formalization.yaml`.

Source of record: `rns_sieve_6.lean`, Part B Step 5 and Lemma 3. The source's
`hardy_littlewood_conjecture` also takes an admissibility proof as an argument
that its body never uses; it is dropped here, so the twin-pattern instance can
be written without a proof term in this file.
-/

namespace RNS.HardyLittlewood

/-- **The Hardy–Littlewood conjecture** for an offset pattern (open, never
claimed): the actual count of prime patterns below the bound is
asymptotically equivalent to the predicted main term.

It is meant only for admissible patterns, though the definition is written for
every pattern. For a pattern that is not admissible the predicted term is 0
(some wheel has no free position). The statement is then false when the
pattern still has a prime start: for {0, 2, 4} the count is 1 from N = 4 on
(the start 3). It holds trivially, as 0 against 0, when there is none, as for
{0, 1, 2}. -/
def hardy_littlewood_conjecture (T : Finset Nat) : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun N => (actual_tuple_count T N : Real))
    (fun N => hardy_littlewood_main_term T N)

/-- In plain words: If the Hardy-Littlewood prediction for twin primes is true, there are infinitely
many twin primes.

**The conjecture would give infinitely many twin primes.** If the
Hardy–Littlewood conjecture holds for the twin pattern {0, 2}, then there are
infinitely many primes whose successor-but-one is also prime. -/
def infinite_twin_primes_of_hardy_littlewood_conjecture : Prop :=
  hardy_littlewood_conjecture ({0, 2} : Finset Nat) →
    {n : ℕ | n.Prime ∧ (n + 2).Prime}.Infinite

end RNS.HardyLittlewood
