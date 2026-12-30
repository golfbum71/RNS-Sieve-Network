/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.SophieGermainPowers.Conclusions
import Mathlib.NumberTheory.LegendreSymbol.Basic  -- `ZMod.pow_div_two_eq_neg_one_or_one` (Euler)

/-!
# Proofs for SophieGermainPowers

Imports claims only, never other nodes' proofs. Rests on no other node.

On the wheel of size `2p + 1`, half of (the wheel minus one) is `p`, so
Mathlib's `ZMod.pow_div_two_eq_neg_one_or_one` (Euler: a nonzero position
raised to half of (the wheel minus one) is 1 or -1) is exactly the claim at
the positions the wheel does not block.
-/

namespace RNS.SophieGermainPowers

/-- **Three positions for p-th powers**, proved. -/
theorem pth_power_positions_holds : pth_power_positions := by
  -- Take p with 2p + 1 prime (so p is not 0, as 1 is not prime), and any whole number t.
  intro p hq t
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact Nat.not_prime_one hq
  have : Fact (2 * p + 1).Prime := ⟨hq⟩
  -- Turn "the power, then reduce" into "reduce, then the power".
  push_cast
  -- Either t sits at position 0 on the wheel or it does not.
  by_cases ht : (t : ZMod (2 * p + 1)) = 0
  -- At 0: its p-th power is 0.
  · left
    rw [ht, zero_pow hp0]
  -- Elsewhere: its p-th power is 1 or −1, by Euler, since half of (the wheel minus one) is p.
  · right
    have h := ZMod.pow_div_two_eq_neg_one_or_one (2 * p + 1) ht
    rwa [show (2 * p + 1) / 2 = p by omega] at h

end RNS.SophieGermainPowers

#print axioms RNS.SophieGermainPowers.pth_power_positions_holds
