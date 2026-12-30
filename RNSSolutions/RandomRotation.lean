/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.SurvivorCount.Conclusions
import RNSNetwork.Nodes.RandomRotation.Conclusions
import RNSSolutions.Shared.WheelFacts
import Mathlib

/-!
# Proofs for RandomRotation

Imports claims only, never other nodes' proofs. The claim is a step: it takes
`SurvivorCount.general_survivor_count` as a named hypothesis, joined in
`RNSSolutions/Assemble.lean`.

Idea. For the share:
the surviving shifts number the product of the wheel size minus `w`
(`general_survivor_count`), the cycle length is the product of the wheel
sizes, and a product of quotients is the quotient of the products. On each
wheel the pattern occupies at most as many positions as the wheel has, so the
subtraction is exact.
-/

namespace RNS.RandomRotation

/-- The claim `survivor_share_eq_prod`, from the general survivor count
(`SurvivorCount.general_survivor_count`). -/
theorem survivor_share_eq_prod_step (h : RNS.SurvivorCount.general_survivor_count) :
    survivor_share_eq_prod := by
  intro T limit
  -- The survivor count is the product over the wheels of (wheel − covered positions).
  rw [h T limit]
  -- The cycle length is the product of the wheels.
  unfold primorial_modulus
  -- Turn both into real-number products and divide them term by term.
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  -- Now check one wheel at a time.
  refine Finset.prod_congr rfl (fun q hq => ?_)
  -- The wheel is prime, so it is not zero.
  have hqp : q.Prime := (Finset.mem_filter.mp hq).2
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hqp.ne_zero
  -- (wheel − covered) is an honest subtraction, since covered is at most the wheel.
  rw [Nat.cast_sub (WheelFacts.w_le T hqp.pos)]
  -- The cycle length's product is over `id` (`primorial_modulus`), so its factor reads `id q`.
  simp only [id]
  -- (wheel − covered) / wheel = 1 − covered / wheel.
  rw [sub_div, div_self hq0]

#print axioms RNS.RandomRotation.survivor_share_eq_prod_step

end RNS.RandomRotation
