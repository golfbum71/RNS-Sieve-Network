/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BirchTateRational.Conclusions
import RNSNetwork.Nodes.UnitSquares24.Conclusions
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic

/-!
# Proofs for BirchTateRational

Built clean by `lake build RNSSolutions` on 2026-11-22; `#print axioms` shows only
`propext`, `Classical.choice`, `Quot.sound`.

ζ(−1) from Mathlib's value of zeta at negative whole numbers through the
Bernoulli numbers (`riemannZeta_neg_nat_eq_bernoulli`, Bernoulli 2 = 1/6). The
largest cycle on which every open position squares to 1 is 24 by
`UnitSquares24.units_square_one_iff`, taken as a named hypothesis.
-/

namespace RNS.BirchTateRational

/-- The claim `zeta_neg_one`: the zeta function at −1 is −1/12. -/
theorem zeta_neg_one_holds : zeta_neg_one := by
  unfold zeta_neg_one
  -- Mathlib: zeta at −n equals a Bernoulli number formula; take n = 1.
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  -- The second Bernoulli number is 1/6; simplify the formula with it.
  norm_num [bernoulli_two] at h
  -- Substitute, and the arithmetic gives −1/12.
  rw [h]
  norm_num

/-- The claim `w2_times_zeta`, from `UnitSquares24.units_square_one_iff` (every open position
squares to 1 exactly for cycle lengths dividing 24) and `zeta_neg_one`. -/
theorem w2_times_zeta_step (h : RNS.UnitSquares24.units_square_one_iff) (hz : zeta_neg_one) :
    w2_times_zeta := by
  -- The cycle length is 24: it is nonzero, every open position on it squares to 1 (24 divides 24),
  -- any other such length divides 24 and so is at most 24, and it equals 24.
  refine ⟨24, by norm_num, (h 24 (by norm_num)).mpr dvd_rfl,
    fun k hk hu => Nat.le_of_dvd (by norm_num) ((h k hk).mp hu), rfl, ?_⟩
  -- What is left is 24 times the zeta value at −1; put in −1/12.
  unfold zeta_neg_one at hz
  rw [hz]
  -- 24 × (−1/12) = −2.
  norm_num

end RNS.BirchTateRational

#print axioms RNS.BirchTateRational.zeta_neg_one_holds
#print axioms RNS.BirchTateRational.w2_times_zeta_step
