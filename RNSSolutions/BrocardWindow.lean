/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib
import RNSNetwork.Nodes.BrocardWindow.Conclusions

/-!
# Proofs for BrocardWindow

Rests on no other node. Built clean on GitHub (standard axioms only,
2026-11-14).

The mark formula is the difference of two squares. The window condition is
the same identity moved across an inequality. The collision rule is: two
different primes dividing a number have their product dividing it; the
cofactor is above 1 because the product alone is below the window, and 2, 3
and 4 are off the 6n±1 tracks. The row rules compare the mark with the
wheel's cube or fourth power.
-/

namespace RNS.BrocardWindow

/-- The claim `mark_formula`: pure algebra. -/
theorem mark_formula_holds : mark_formula := by
  intro q d i
  -- Expand both sides.
  ring

/-- The claim `mark_in_window_iff`: unpack the window's two inequalities. -/
theorem mark_in_window_iff_holds : mark_in_window_iff := by
  intro q d i g
  -- Two directions; each pair of inequalities follows from the other by expanding the squares.
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith [h1, h2]
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith [h1, h2]

/-- The claim `collision_product`. -/
theorem collision_product_holds : collision_product := by
  intro q₁ q₂ n h₁ h₂ hne hd₁ hd₂
  -- Two different primes share no factor, so if both divide a number, their product does.
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes h₁ h₂).mpr hne) hd₁ hd₂

/-- The claim `collision_cofactor`. -/
theorem collision_cofactor_holds : collision_cofactor := by
  -- Take the base prime, two wheels and the leftover factor t (odd, not a multiple of 3).
  intro p q₁ q₂ t hprod hwin h2 h3
  -- t is at least 2:
  have ht : 2 ≤ t := by
    by_contra hcon
    -- otherwise t is at most 1,
    have h1 : t ≤ 1 := by omega
    -- so the shared place is at most the product of the wheels,
    have hle : q₁ * q₂ * t ≤ q₁ * q₂ * 1 := Nat.mul_le_mul (Nat.le_refl (q₁ * q₂)) h1
    -- which is below the base prime's square. Contradiction with being above it.
    linarith [hprod, hwin, hle]
  -- t is at least 2, odd and not a multiple of 3, so it is at least 5.
  omega

/-- The claim `no_collision_large_product`. -/
theorem no_collision_large_product_holds : no_collision_large_product := by
  intro p N q₁ q₂ t hbig hprod hwin h2 h3
  -- The leftover is at least 5 (claim above),
  have h5 : 5 ≤ t := collision_cofactor_holds p q₁ q₂ t hprod hwin h2 h3
  -- so the shared place is at least 5 times the product,
  have hle : q₁ * q₂ * 5 ≤ q₁ * q₂ * t := Nat.mul_le_mul (Nat.le_refl (q₁ * q₂)) h5
  -- which reaches the next prime's square.
  linarith [hbig, hle]

/-- The claim `large_wheel_row`. -/
theorem large_wheel_row_holds : large_wheel_row := by
  intro q a b N hq ha hb
  -- The two factors multiply to at least the wheel squared,
  have h1 : q * q ≤ a * b := Nat.mul_le_mul ha hb
  -- so wheel × row is at least the wheel cubed,
  have h2 : q * (q * q) ≤ q * (a * b) := Nat.mul_le_mul (Nat.le_refl q) h1
  -- which reaches the next prime's square.
  linarith [hq, h2]

/-- The claim `middle_wheel_row`. -/
theorem middle_wheel_row_holds : middle_wheel_row := by
  intro q a b e N hq ha hb he
  -- Two factors multiply to at least the wheel squared,
  have h1 : q * q ≤ a * b := Nat.mul_le_mul ha hb
  -- three to at least the wheel cubed,
  have h2 : q * q * q ≤ a * b * e := Nat.mul_le_mul h1 he
  -- so wheel × row is at least the wheel to the fourth,
  have h3 : q * (q * q * q) ≤ q * (a * b * e) := Nat.mul_le_mul (Nat.le_refl q) h2
  -- which reaches the next prime's square.
  linarith [hq, h3]

end RNS.BrocardWindow

#print axioms RNS.BrocardWindow.mark_formula_holds
#print axioms RNS.BrocardWindow.mark_in_window_iff_holds
#print axioms RNS.BrocardWindow.collision_product_holds
#print axioms RNS.BrocardWindow.collision_cofactor_holds
#print axioms RNS.BrocardWindow.no_collision_large_product_holds
#print axioms RNS.BrocardWindow.large_wheel_row_holds
#print axioms RNS.BrocardWindow.middle_wheel_row_holds
