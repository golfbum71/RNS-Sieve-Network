/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# ErdosSmallGaps — some prime gaps are well below average

The average gap between consecutive primes near `p` is about log `p`. Erdős
(1940) showed that the gap is below a fixed fraction of the average
infinitely often: there is a positive `c` such that, for infinitely many
primes `p`, the next prime comes before `p + (1 − c) log p`.

The argument (Ford, Theorem 7.1), following Erdős' band argument with
Selberg's pair bound and the pair factor's second moment as the inputs. Take the primes
between `X` and `2X`. If every one of them had its next prime at least
`(1 − c) log X` away, then the gaps would add up to more than `X` unless many
gaps fell in the narrow band from `(1 − c) log X` to `(1 + c) log 2X`. But
Selberg's bound for prime pairs at each gap, added over the band, shows that
few gaps fall there: the band is narrow, so even a crude constant in the pair
bound is enough. The two counts clash once `c` is small and `X` is large.

The band's sum of the pair factor uses its second moment (from
`Schnirelmann`), so no averaging lemma for the factor over short ranges is
needed.

Proof: `RNSSolutions/ErdosSmallGaps.lean`. Rests on `SelbergTwinRails`
(the pair bound at every gap), `Schnirelmann` (the second moment of the pair
factor) and `PrimeNumberTheorem`. Metadata: `formalization.yaml`.
-/

namespace RNS.ErdosSmallGaps

/-- In plain words: There is a fixed positive c such that, past any starting point, some prime p has
its next prime q closer than (1 − c) times log p: infinitely often a gap between consecutive primes
is below a fixed fraction of the average gap.

**Erdős: gaps below the average, infinitely often.** -/
def erdos_small_gaps : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, ∃ p q : ℕ, M ≤ p ∧ p.Prime ∧ q.Prime ∧ p < q ∧
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) ∧ ((q - p : ℕ) : ℝ) < (1 - c) * Real.log p

end RNS.ErdosSmallGaps
