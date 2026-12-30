/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.VonKochBound.Conclusions
import Mathlib.Tactic

/-!
# Proofs for VonKochBound

Von Koch's bound itself is cited, not proved. The size
comparison: past e^(4/C), `C` times the logarithm exceeds 4.
-/

namespace RNS.VonKochBound

/-- The claim `four_mul_sqrt_lt_const_mul_sqrt_mul_log`: past e^(4/C), four times the square root
is less than `C` times the square root times the logarithm. -/
theorem four_mul_sqrt_lt_const_mul_sqrt_mul_log_holds :
    four_mul_sqrt_lt_const_mul_sqrt_mul_log := by
  -- Take a positive constant and a number past e^(4/C).
  intro C x hC hx
  -- It is positive, since e^(4/C) is.
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  -- Its logarithm is bigger than 4/C, so C times it is bigger than 4.
  have hlog : 4 / C < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hx
  have hClog : 4 < C * Real.log x := by
    rw [div_lt_iff₀ hC] at hlog
    linarith
  -- Its square root is positive.
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  -- Multiply "4 < C × logarithm" by the positive square root.
  nlinarith

end RNS.VonKochBound

#print axioms RNS.VonKochBound.four_mul_sqrt_lt_const_mul_sqrt_mul_log_holds
