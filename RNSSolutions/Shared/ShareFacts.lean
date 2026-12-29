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

* `share_eq_prod_gen`: the share of the cycle that survives a pattern is the
  product over the wheels of (wheel − covered positions) over the wheel.
* `share_eq_prod`: for the single offset 0 that is the product of
  (wheel − 1) over the wheel.

Both take `SurvivorCount.general_survivor_count` as a named hypothesis.
-/

namespace RNS.ShareFacts

open RNS.SurvivorCount RNS.WheelFacts

/-- **Routine.** The survivors of a pattern, as a share of the cycle, are the product over the wheels
of the wheel size minus the covered positions, over the wheel size. -/
theorem share_eq_prod_gen (hgen : general_survivor_count) (T : Finset Nat) (limit : Nat) :
    ((wheel_survivors_gen T limit).card : Real) / (primorial_modulus limit : Real)
      = ∏ q ∈ active_primes limit, (((q : Real) - w T q) / q) := by
  -- The survivor count is the product of (q − covered) and the cycle is the product of q;
  -- divide them wheel by wheel.
  rw [hgen T limit, primorial_modulus, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun q hq => ?_)
  -- The subtraction is honest: a pattern covers at most q positions.
  rw [Nat.cast_sub (w_le T (prime_of_mem_active_primes hq).pos), id_eq]

/-- **Routine.** The survivors of the single offset 0, as a share of the cycle, are the product over
the wheels of the wheel size minus 1 over the wheel size. -/
theorem share_eq_prod (hgen : general_survivor_count) (limit : Nat) :
    ((wheel_survivors_gen {0} limit).card : Real) / (primorial_modulus limit : Real)
      = ∏ q ∈ active_primes limit, (((q : Real) - 1) / q) := by
  -- The offset 0 covers one position on each wheel.
  simpa only [w_singleton_zero, Nat.cast_one] using share_eq_prod_gen hgen {0} limit

end RNS.ShareFacts
