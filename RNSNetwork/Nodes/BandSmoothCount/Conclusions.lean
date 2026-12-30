/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.SmoothNumbers.Conclusions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# BandSmoothCount — few numbers are built only from mid-sized wheels

Take a set `W` of prime wheels, each at most `z` and at least twice `e` to
the `t`. The numbers up to `Y` built only from these wheels number at most
`Y` times

  `e` to the (`−(t / log z) · log Y + Σ 1/p + t e^t (1 + (log 4 + 4) / log z) + e^(2t) Σ 1/p²`),

the sums running over the wheels of `W`. The saving is the first term: when
`log Y / log z` (how many wheel sizes it takes to reach `Y`) is large, a
suitable `t` makes the whole exponent very negative.

This is Rankin's trick (`SmoothNumbers`) with the exponent `1 − t / log z`,
made explicit: on each wheel `p` the factor `1 / (1 − p^(t / log z − 1))` is at
most `e` to the (`1/p + (t / log z) e^t (log p / p) + e^(2t) / p²`), and the
middle terms add up, by Mertens' first theorem (`MertensFirstTauCeti`), to at
most `t e^t (1 + (log 4 + 4) / log z)`.

It is the count that stage 2 of `ErdosRankin` needs for the numbers built from
the middle wheels.

Proof: `RNSSolutions/BandSmoothCount.lean`. Rests on `SmoothNumbers` (Rankin's
bound) and `MertensFirstTauCeti`. Metadata: `formalization.yaml`.
-/

namespace RNS.BandSmoothCount

open RNS.SmoothNumbers

/-- In plain words: For prime wheels each at most z and at least 2e^t (with t > 0, z ≥ 1 and 2t ≤ log
z), the numbers up to Y built only from those wheels number at most Y times e to the (−(t/log z) log
Y + the sum of 1/p + t e^t (1 + (log 4 + 4)/log z) + e^(2t) times the sum of 1/p²).

**The count of numbers built from a band of wheels.** -/
def band_smooth_bound : Prop :=
  ∀ (W : Finset ℕ) (Y : ℕ) (z t : ℝ), 1 ≤ z → 0 < t → 2 * t ≤ Real.log z →
    (∀ p ∈ W, p.Prime ∧ (p : ℝ) ≤ z ∧ 2 * Real.exp t ≤ p) →
    ((factored_upto W Y).card : ℝ) ≤ Y * Real.exp (-(t / Real.log z) * Real.log Y
      + ∑ p ∈ W, 1 / (p : ℝ) + t * Real.exp t * (1 + (Real.log 4 + 4) / Real.log z)
      + Real.exp (2 * t) * ∑ p ∈ W, 1 / (p : ℝ) ^ 2)

end RNS.BandSmoothCount
