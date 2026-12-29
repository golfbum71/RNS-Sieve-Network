/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.SmallDivisorPulse.Conclusions
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Proofs for SmallDivisorPulse

Built clean by `lake build RNSSolutions` on 2026-11-23; `#print axioms` shows only
`propext`, `Classical.choice`, `Quot.sound`.

At the time `1 / j`, a speed not divisible by `j` leaves a remainder from 1 to
`j - 1`, so the runner is at least one `j`-th of a lap from the start both ways,
and one `j`-th is at least one over the number of runners. For the product:
each small number either divides some speed, hence the product, or gives a
lonely time by the first claim.
-/

namespace RNS.SmallDivisorPulse

open RNS.LonelyRunner

/-- The claim `small_divisor_time_works`: when `j` (from 2 up to the number of runners) divides no
speed, time 1/`j` is lonely. -/
theorem small_divisor_time_works_holds : small_divisor_time_works := by
  -- Take the speeds, and the number `j`.
  intro S j hj2 hjc hnd
  -- The time is positive (j is at least 2); now check each runner's speed `v`.
  refine ⟨by omega, fun v hv => ?_⟩
  -- `j` is positive ...
  have hj : (0 : ℤ) < j := by exact_mod_cast (show 0 < j by omega)
  -- ... and at most the number of runners plus 1.
  have hjc' : (j : ℤ) ≤ (S.card : ℤ) + 1 := by exact_mod_cast hjc
  -- The remainder of `v` on division by `j` is at least 0 ...
  have hr0 : 0 ≤ v % (j : ℤ) := Int.emod_nonneg v (ne_of_gt hj)
  -- ... and below `j` ...
  have hr1 : v % (j : ℤ) < j := Int.emod_lt_of_pos v hj
  -- ... and not 0, since `j` does not divide `v`.
  have hrne : v % (j : ℤ) ≠ 0 := fun h => hnd v hv (Int.dvd_of_emod_eq_zero h)
  -- So the remainder is at least 1 ...
  have hr2 : 1 ≤ v % (j : ℤ) := by omega
  -- ... and `j` minus the remainder is also at least 1: the runner is at least 1/`j` of the track
  -- from the start on both sides.
  have hr3 : 1 ≤ (j : ℤ) - v % (j : ℤ) := by omega
  -- "Far" is a pair of inequalities about that position; unfold it.
  unfold far
  rw [mul_one]
  push_cast
  -- Both inequalities follow from the bounds above.
  constructor <;> nlinarith

/-- The claim `counterexample_lcm_dvd_product`, from `small_divisor_time_works`. -/
theorem counterexample_lcm_dvd_product_step (h : small_divisor_time_works) :
    counterexample_lcm_dvd_product := by
  -- Take speeds with no lonely time.
  intro S hS
  -- To show a least common multiple divides the product, show each number from 2 up to the number
  -- of runners does.
  apply Finset.lcm_dvd
  intro j hj
  rw [Finset.mem_Icc] at hj
  -- Either `j` divides some speed or it divides none.
  by_cases hex : ∃ v ∈ S, (j : ℤ) ∣ v
  -- If it divides a speed, it divides the product of all the speeds.
  · obtain ⟨v, hv, hjv⟩ := hex
    exact dvd_trans hjv (Finset.dvd_prod_of_mem (fun w : ℤ => w) hv)
  -- If it divided none, time 1/`j` would be lonely (the claim above), but there is no lonely time.
  · exfalso
    have hnd : ∀ v ∈ S, ¬ (j : ℤ) ∣ v := fun v hv h' => hex ⟨v, hv, h'⟩
    exact hS ⟨j, 1, h S j hj.1 hj.2 hnd⟩

/-- The claim `counterexample_lcm_dvd_product`, proved outright by plugging in the claim above. -/
theorem counterexample_lcm_dvd_product_holds : counterexample_lcm_dvd_product :=
  counterexample_lcm_dvd_product_step small_divisor_time_works_holds

end RNS.SmallDivisorPulse

#print axioms RNS.SmallDivisorPulse.small_divisor_time_works_holds
#print axioms RNS.SmallDivisorPulse.counterexample_lcm_dvd_product_holds
