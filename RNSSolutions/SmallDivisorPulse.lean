/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.SmallDivisorPulse.Conclusions
import RNSNetwork.Nodes.FieldSizeTimes.Conclusions
import RNSSolutions.Shared.LonelyFacts
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Proofs for SmallDivisorPulse

At the time `1 / j`, a speed not divisible by `j` is not at the start, so it is
at least one `j`-th of a lap from the start (FieldSizeTimes' `field_size_far_iff`,
a named hypothesis), and one `j`-th is at least one over the number of runners. For the product:
each small number either divides some speed, hence the product, or gives a
lonely time by the first claim.
-/

namespace RNS.SmallDivisorPulse

open RNS.LonelyRunner

/-- The claim `small_divisor_time_works`, from FieldSizeTimes' `field_size_far_iff`: when `j` (from 2
up to the number of runners) divides no speed, time 1/`j` is lonely. -/
theorem small_divisor_time_works_step (hF : RNS.FieldSizeTimes.field_size_far_iff) :
    small_divisor_time_works := by
  intro S j hj2 hjc hnd
  have hj : 0 < j := by omega
  refine ⟨hj, fun v hv => ?_⟩
  -- The speed `v` is not at the start at time 1/`j`, so it is far enough for `j` runners,
  have hfar : far j j (v * 1) := (hF j (v * 1) hj).mpr (by rw [mul_one]; exact hnd v hv)
  -- and there are at least `j` runners.
  exact RNS.LonelyFacts.far_mono hj hjc hfar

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

end RNS.SmallDivisorPulse

#print axioms RNS.SmallDivisorPulse.small_divisor_time_works_step
#print axioms RNS.SmallDivisorPulse.counterexample_lcm_dvd_product_step
