/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.PatternUpperBound.Conclusions     -- `pattern_count_le`
import RNSNetwork.Nodes.PatternReciprocals.Conclusions    -- `position_count`, `reciprocal_of`
import RNSNetwork.Vocabulary                              -- `sophie_germain`

/-!
# GermainReciprocals — the Sophie Germain primes' reciprocals add up to a finite total

A Sophie Germain prime is a prime `p` with `2p + 1` also prime. In the network's
terms it is a position where both linear forms `n` and `2n + 1` are prime: the
pattern of the two forms `(1, 0)` and `(2, 1)`.

On every wheel from 3 up the two forms block two different positions (0 and
half of (the wheel minus one), that is `(q - 1)/2` on the wheel of size `q`),
so no odd wheel is bad and the bad factor of `PatternUpperBound` is 1. Hence:

* the Sophie Germain primes up to `N` number at most a constant times
  N / log² N from some start on (`PatternUpperBound`);
* the sum of their reciprocals is finite (`PatternReciprocals`' general fact).

Proof: `RNSSolutions/GermainReciprocals.lean`. Rests on `PatternUpperBound`,
`BadWheels` and `PatternReciprocals`. Metadata: `formalization.yaml`.
-/

namespace RNS.GermainReciprocals

/-- In plain words: From some point on, the Sophie Germain primes up to N number at most a constant
times N divided by the square of log N.

**At most a constant times N / log² N.** From some start on, the Sophie
Germain primes up to `N` number at most a constant times N / log² N. -/
def germain_count_le : Prop :=
  ∃ C N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
    (RNS.PatternReciprocals.position_count RNS.sophie_germain N : ℝ) ≤ C * N / Real.log N ^ 2

/-- In plain words: Adding up 1 over each Sophie Germain prime gives a finite total.

**The reciprocals add up to a finite total.** -/
def germain_reciprocal_summable : Prop :=
  Summable (RNS.PatternReciprocals.reciprocal_of RNS.sophie_germain)

end RNS.GermainReciprocals
