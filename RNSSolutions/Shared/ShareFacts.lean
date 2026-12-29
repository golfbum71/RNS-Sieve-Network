/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.Real.Basic
import RNSNetwork.Nodes.SurvivorCount.Conclusions
import RNSSolutions.Shared.WheelFacts

/-!
# The survivor share as a product, shared by several proofs

* `share_eq_prod`: the share of the cycle that survives every wheel is the
  product over the wheels of (wheel − 1) over the wheel. It takes
  `SurvivorCount.general_survivor_count` as a named hypothesis.
-/

namespace RNS.ShareFacts

open RNS.SurvivorCount RNS.WheelFacts

/-- **Routine.** The survivors of the single offset 0, as a share of the cycle, are the product over
the wheels of the wheel size minus 1 over the wheel size. -/
theorem share_eq_prod (hgen : general_survivor_count) (limit : Nat) :
    ((wheel_survivors_gen {0} limit).card : Real) / (primorial_modulus limit : Real)
      = ∏ q ∈ active_primes limit, (((q : Real) - 1) / q) := by
  -- The survivor count is the product of (q − 1), since the offset 0 covers one position on each
  -- wheel; the cycle is the product of q.
  rw [hgen {0} limit, primorial_modulus]
  simp only [w_singleton_zero]
  -- Divide the products factor by factor.
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun q hq => ?_)
  -- (q − 1) is an honest subtraction since q ≥ 1.
  rw [Nat.cast_sub (prime_of_mem_active_primes hq).one_le]
  simp

end RNS.ShareFacts
