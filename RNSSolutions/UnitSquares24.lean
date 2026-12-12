/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.UnitSquares24.Conclusions
import Mathlib.Tactic

/-!
# Proofs for UnitSquares24

Built clean by `lake build RNSSolutions` on 2026-11-22; `#print axioms` shows only
`propext`, `Classical.choice`, `Quot.sound`.

Divisors of 24: every unit of the cycle of 24 squares to 1 (a finite check),
and the units of a divisor all come from units of 24
(`ZMod.unitsMap_surjective`).

Conversely: if 5 divides the cycle length, the position 2 on the wheel of 5
lifts to an open position of the cycle, and 2 squared is not 1 on the wheel of
5; otherwise 5 itself is open, and 5 squared being 1 makes the cycle length
divide 25 − 1 = 24.
-/

namespace RNS.UnitSquares24

/-- The claim `units_square_one_iff`: every open position squares to 1 exactly when the cycle length
divides 24. -/
theorem units_square_one_iff_holds : units_square_one_iff := by
  -- Take a nonzero cycle length.
  intro m hm
  haveI : NeZero m := ⟨hm⟩
  -- Two directions.
  constructor
  -- First direction: if every open position squares to 1, the length divides 24.
  · intro h
    -- Either 5 divides the length or it does not.
    by_cases h5 : 5 ∣ m
    -- If 5 divides it, this is impossible:
    · exfalso
      -- the open position 2 on the wheel of 5 comes from some open position `v` on the cycle;
      obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective h5 (ZMod.unitOfCoprime 2 (by decide))
      -- `v` squares to 1 on the cycle, so its image squares to 1 on the wheel of 5;
      have h1 : (ZMod.unitsMap h5 v) ^ 2 = 1 := by rw [← map_pow, h v, map_one]
      -- that image is 2,
      rw [hv] at h1
      -- so 2 × 2 = 1 on the wheel of 5,
      have h2 := congrArg (fun u : (ZMod 5)ˣ => (u : ZMod 5)) h1
      simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h2
      -- but 4 is not 1 there. Contradiction.
      exact absurd h2 (by decide)
    -- If 5 does not divide the length, then 5 is an open position on the cycle,
    · have hc : Nat.Coprime 5 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5
      -- so 5 squared is 1 on the cycle,
      have h1 := congrArg (fun u : (ZMod m)ˣ => (u : ZMod m)) (h (ZMod.unitOfCoprime 5 hc))
      simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h1
      -- that is, 25 and 1 are the same position,
      have h2 : ((25 : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
        rw [show (25 : ℕ) = 5 ^ 2 by norm_num, Nat.cast_pow, h1, Nat.cast_one]
      -- so 25 and 1 leave the same remainder on division by the length,
      rw [ZMod.natCast_eq_natCast_iff'] at h2
      have h3 : 1 ≡ 25 [MOD m] := h2.symm
      -- and so the length divides 25 − 1 = 24.
      exact (Nat.modEq_iff_dvd' (by norm_num)).mp h3
  -- Second direction: if the length divides 24, every open position squares to 1.
  · intro hdvd u
    -- Each open position comes from an open position `v` on the cycle of 24.
    obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hdvd u
    -- On the cycle of 24, every position with an inverse squares to 1; Lean checks all 24 × 24
    -- pairs.
    have key : ∀ x y : ZMod 24, x * y = 1 → x ^ 2 = 1 := by decide +kernel
    -- So `v` squares to 1 ...
    have hv : v ^ 2 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact key _ _ v.mul_inv)
    -- ... and so does its image.
    rw [← map_pow, hv, map_one]

/-- The claim `prime_sq_mod_24`, from `units_square_one_iff`. -/
theorem prime_sq_mod_24_step (h : units_square_one_iff) : prime_sq_mod_24 := by
  -- Take a prime from 5 on.
  intro p hp h5
  -- It shares no factor with 24:
  have hc : Nat.Coprime p 24 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    -- if it divided 24 it would be at most 24,
    intro hd
    have hle := Nat.le_of_dvd (by norm_num) hd
    -- and checking each prime up to 24, only 2 and 3 divide 24, and those are below 5.
    interval_cases p <;> first | omega | norm_num at hp
  -- So it is an open position on the cycle of 24, and squares to 1 there.
  have h1 := congrArg (fun u : (ZMod 24)ˣ => (u : ZMod 24))
    (((h 24 (by norm_num)).mpr dvd_rfl) (ZMod.unitOfCoprime p hc))
  simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at h1
  -- That is, its square and 1 are the same position on the cycle of 24,
  have h2 : ((p ^ 2 : ℕ) : ZMod 24) = ((1 : ℕ) : ZMod 24) := by
    rw [Nat.cast_pow, h1, Nat.cast_one]
  -- so its square leaves remainder 1 on division by 24.
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  simpa using h2

/-- The claim `prime_sq_mod_24`, proved outright by plugging in the claim above. -/
theorem prime_sq_mod_24_holds : prime_sq_mod_24 :=
  prime_sq_mod_24_step units_square_one_iff_holds

end RNS.UnitSquares24

#print axioms RNS.UnitSquares24.units_square_one_iff_holds
#print axioms RNS.UnitSquares24.prime_sq_mod_24_holds
