/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

/-!
# Reaching every multiple of a common factor, shared by several proofs

* `gcd_split_of_not_dvd`: if `g` does not divide `u`, then the size of `g` is at
  least twice the common factor of the two, and the multiples of `u` reach every
  multiple of that common factor, up to multiples of `g` (Bézout's identity).
-/

namespace RNS.GcdFacts

/-- **Step.** Let `g` be nonzero and not divide `u`. Then the size of `g` is `D × E` with `D`
positive and `E` at least 2, and a fixed multiplier `A` sends every `c` to `c × D`, up to a multiple
of `g`: `u × (A × c) = c × D + |g| × t`. (`D` is the greatest common factor of `u` and `g`.) -/
theorem gcd_split_of_not_dvd {g u : ℤ} (hg : g ≠ 0) (hgu : ¬ g ∣ u) :
    ∃ D E A : ℤ, 0 < D ∧ 2 ≤ E ∧ |g| = D * E ∧
      ∀ c : ℤ, ∃ t : ℤ, u * (A * c) = c * D + |g| * t := by
  -- Let D be the greatest common factor of u and g; it is positive.
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = (Int.gcd u g : ℤ) := ⟨_, rfl⟩
  have hDu : D ∣ u := by rw [hD]; exact Int.gcd_dvd_left u g
  obtain ⟨e, he⟩ : D ∣ g := by rw [hD]; exact Int.gcd_dvd_right u g
  have hDnn : 0 ≤ D := by rw [hD]; exact Int.natCast_nonneg _
  have hD0 : D ≠ 0 := by
    intro h
    rw [h, zero_mul] at he
    exact hg he
  have he0 : e ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact hg he
  -- The size of g is D × |e|,
  refine ⟨D, |e|, Int.gcdA u g, lt_of_le_of_ne hDnn (Ne.symm hD0), ?_, ?_, ?_⟩
  -- and |e| is at least 2: if it were 1, then g = ±D would divide u.
  · by_contra hlt
    have h0 : 0 < |e| := abs_pos.mpr he0
    have h1 : |e| = 1 := by omega
    apply hgu
    rcases (abs_eq zero_le_one).mp h1 with h | h
    · rw [he, h, mul_one]
      exact hDu
    · rw [he, h, mul_neg_one]
      exact neg_dvd.mpr hDu
  · rw [he, abs_mul, abs_of_nonneg hDnn]
  -- Bézout: D = u × A + g × B, and g = |g| × σ for a sign σ.
  · intro c
    have hbez : D = u * Int.gcdA u g + g * Int.gcdB u g := by
      rw [hD]
      exact Int.gcd_eq_gcd_ab u g
    obtain ⟨σ, hσ⟩ := abs_dvd_self g
    refine ⟨-(σ * Int.gcdB u g * c), ?_⟩
    linear_combination (-c) * hbez - c * Int.gcdB u g * hσ

end RNS.GcdFacts
