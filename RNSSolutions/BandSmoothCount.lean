/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BandSmoothCount.Conclusions
import RNSNetwork.Nodes.MertensFirstTauCeti.Conclusions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Proofs for BandSmoothCount

Built clean by `lake build RNSSolutions` on 2026-12-27; `#print axioms` shows only
the standard three.

Imports claims only. The step takes Rankin's bound and Mertens' first theorem
as named hypotheses; the arrows are joined in `RNSSolutions/Assemble.lean`.

With `η = t / log z` (at most one half), Rankin's bound at the exponent `1 − η`
gives `Y^(1 − η)` times the product over the wheels of `1 / (1 − u_p)`, with
`u_p = p^η / p`. Here `p^η = e^s` with `s = η log p` between 0 and `t`, so
`p^η ≤ 1 + s e^t` and `u_p ≤ e^t / p ≤ 1/2`. For `u` between 0 and 1/2,
`1 / (1 − u) ≤ e^(u + u²)`. Adding the exponents and using Mertens' first
theorem for the sum of `log p / p` gives the bound.
-/

namespace RNS.BandSmoothCount

open RNS.SmoothNumbers RNS.MertensFirstTauCeti

/-- **Routine.** For u between 0 and 1/2: 1/(1 − u) ≤ e^(u + u²). -/
theorem inv_one_sub_le_exp (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    (1 - u)⁻¹ ≤ Real.exp (u + u ^ 2) := by
  have h1u : 0 < 1 - u := by linarith
  have hv : 0 ≤ u + u ^ 2 := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hv
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 / 8 := by nlinarith
  have hpoly : 0 ≤ 1 - u - u ^ 2 - u ^ 3 := by linarith
  have key : 1 ≤ (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) := by
    nlinarith [mul_nonneg (sq_nonneg u) hpoly]
  have key2 : 1 ≤ (1 - u) * Real.exp (u + u ^ 2) :=
    le_trans key (mul_le_mul_of_nonneg_left hq h1u.le)
  rw [inv_eq_one_div, div_le_iff₀ h1u]
  linarith

/-- **Step.** One wheel's factor in Rankin's product at the exponent 1 − η. -/
theorem wheel_factor_le (p : ℕ) (z t η : ℝ) (ht : 0 < t) (hη0 : 0 ≤ η) (hηz : η * Real.log z = t)
    (hpz : (p : ℝ) ≤ z) (hp2 : 2 * Real.exp t ≤ p) :
    (1 - (p : ℝ) ^ (-(1 - η)))⁻¹
      ≤ Real.exp (1 / (p : ℝ) + η * Real.exp t * (Real.log p / p)
        + Real.exp (2 * t) * (1 / (p : ℝ) ^ 2)) := by
  have het : 1 ≤ Real.exp t := Real.one_le_exp ht.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  -- p^(−(1 − η)) = p^η / p
  have hu : (p : ℝ) ^ (-(1 - η)) = Real.exp (η * Real.log p) / p := by
    rw [show -(1 - η) = η - 1 by ring, Real.rpow_sub hp0, Real.rpow_one, Real.rpow_def_of_pos hp0,
      mul_comm (Real.log p) η]
  -- s = η log p lies between 0 and t
  have hs0 : 0 ≤ η * Real.log p := mul_nonneg hη0 hlogp
  have hst : η * Real.log p ≤ t := by
    rw [← hηz]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hpz) hη0
  have hes : Real.exp (η * Real.log p) ≤ Real.exp t := Real.exp_le_exp.mpr hst
  -- e^s ≤ 1 + s e^s ≤ 1 + s e^t
  have hes1 : Real.exp (η * Real.log p) ≤ 1 + η * Real.log p * Real.exp t := by
    have h1 := Real.add_one_le_exp (-(η * Real.log p))
    have h2 : Real.exp (η * Real.log p) * Real.exp (-(η * Real.log p)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : (1 - η * Real.log p) * Real.exp (η * Real.log p) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (η * Real.log p)).le
      nlinarith
    have h4 : η * Real.log p * Real.exp (η * Real.log p) ≤ η * Real.log p * Real.exp t :=
      mul_le_mul_of_nonneg_left hes hs0
    nlinarith
  set u := Real.exp (η * Real.log p) / p with hudef
  have hu0 : 0 ≤ u := by rw [hudef]; positivity
  have hule : u ≤ Real.exp t / p := by
    rw [hudef]; exact div_le_div_of_nonneg_right hes hp0.le
  have hu12 : u ≤ 1 / 2 := by
    have : Real.exp t / p ≤ 1 / 2 := by
      rw [div_le_iff₀ hp0]; linarith
    linarith
  rw [hu]
  refine le_trans (inv_one_sub_le_exp u hu0 hu12) (Real.exp_le_exp.mpr ?_)
  -- u ≤ 1/p + η e^t log p / p and u² ≤ e^(2t)/p²
  have h1 : u ≤ 1 / (p : ℝ) + η * Real.exp t * (Real.log p / p) := by
    rw [hudef]
    have e : 1 / (p : ℝ) + η * Real.exp t * (Real.log p / p)
        = (1 + η * Real.log p * Real.exp t) / p := by ring
    rw [e]
    exact div_le_div_of_nonneg_right hes1 hp0.le
  have h2 : u ^ 2 ≤ Real.exp (2 * t) * (1 / (p : ℝ) ^ 2) := by
    have h := pow_le_pow_left₀ hu0 hule 2
    have e : (Real.exp t / p) ^ 2 = Real.exp (2 * t) * (1 / (p : ℝ) ^ 2) := by
      rw [show 2 * t = t + t by ring, Real.exp_add]; ring
    linarith
  linarith

/-- The claim `band_smooth_bound`, from Rankin's bound and Mertens' first theorem. -/
theorem band_smooth_bound_step (hrk : rankin_upper) (hmf : mertens_first_upper) :
    band_smooth_bound := by
  intro W Y z t hz1 ht htz hW
  have hlogz : 0 < Real.log z := by linarith
  have hlogne : Real.log z ≠ 0 := hlogz.ne'
  -- η = t / log z, at most one half
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = t / Real.log z := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hηdef]; exact div_pos ht hlogz
  have hηz : η * Real.log z = t := by rw [hηdef]; exact div_mul_cancel₀ t hlogz.ne'
  have hη12 : η ≤ 1 / 2 := by
    rw [hηdef, div_le_iff₀ hlogz]; linarith
  have hα : 0 < 1 - η := by linarith
  have hR := hrk W Y (1 - η) (fun p hp => (hW p hp).1) hα
  rcases Nat.eq_zero_or_pos Y with hY | hY
  · -- nothing up to 0
    subst hY
    have h0 : smooth_upto W 0 = ∅ := by
      unfold smooth_upto
      rw [Finset.filter_eq_empty_iff]
      intro n hn
      simp only [Finset.mem_Icc] at hn
      omega
    rw [h0]
    simp
  · have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
    -- Y^(1 − η) = Y e^(−η log Y)
    have hYpow : (Y : ℝ) ^ (1 - η) = Y * Real.exp (-η * Real.log Y) := by
      rw [Real.rpow_def_of_pos hY0,
        show Real.log Y * (1 - η) = Real.log Y + -η * Real.log Y by ring,
        Real.exp_add, Real.exp_log hY0]
    -- the product of the wheel factors
    have hprod : ∏ p ∈ W, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹
        ≤ Real.exp (∑ p ∈ W, (1 / (p : ℝ) + η * Real.exp t * (Real.log p / p)
          + Real.exp (2 * t) * (1 / (p : ℝ) ^ 2))) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have hp2 := (hW p hp).2.2
        have het : 1 ≤ Real.exp t := Real.one_le_exp ht.le
        have hp0 : (0 : ℝ) < p := by linarith
        have hlt : (p : ℝ) ^ (-(1 - η)) < 1 := by
          apply Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
        exact (inv_pos.mpr (by linarith)).le
      · exact wheel_factor_le p z t η ht hη0.le hηz (hW p hp).2.1 (hW p hp).2.2
    -- the sum of log p / p over the wheels: Mertens' first theorem
    have hmert : ∑ p ∈ W, Real.log p / p ≤ Real.log z + (Real.log 4 + 4) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => ?_))
        (hmf z hz1)
      · rw [Nat.mem_primesLE]
        exact ⟨Nat.le_floor (hW p hp).2.1, (hW p hp).1⟩
      · exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    have hsum : ∑ p ∈ W, (1 / (p : ℝ) + η * Real.exp t * (Real.log p / p)
          + Real.exp (2 * t) * (1 / (p : ℝ) ^ 2))
        ≤ ∑ p ∈ W, 1 / (p : ℝ) + t * Real.exp t * (1 + (Real.log 4 + 4) / Real.log z)
          + Real.exp (2 * t) * ∑ p ∈ W, 1 / (p : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : η * Real.exp t * ∑ p ∈ W, Real.log p / p
          ≤ η * Real.exp t * (Real.log z + (Real.log 4 + 4)) :=
        mul_le_mul_of_nonneg_left hmert (mul_nonneg hη0.le (Real.exp_pos t).le)
      have e : η * Real.exp t * (Real.log z + (Real.log 4 + 4))
          = t * Real.exp t * (1 + (Real.log 4 + 4) / Real.log z) := by
        rw [hηdef]; field_simp
        try ring
      linarith
    calc ((smooth_upto W Y).card : ℝ)
        ≤ (Y : ℝ) ^ (1 - η) * ∏ p ∈ W, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ := hR
      _ ≤ (Y * Real.exp (-η * Real.log Y))
          * Real.exp (∑ p ∈ W, (1 / (p : ℝ) + η * Real.exp t * (Real.log p / p)
            + Real.exp (2 * t) * (1 / (p : ℝ) ^ 2))) := by
          rw [hYpow]
          exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = Y * Real.exp (-η * Real.log Y + ∑ p ∈ W, (1 / (p : ℝ)
            + η * Real.exp t * (Real.log p / p) + Real.exp (2 * t) * (1 / (p : ℝ) ^ 2))) := by
          rw [Real.exp_add]; ring
      _ ≤ Y * Real.exp (-(t / Real.log z) * Real.log Y
          + ∑ p ∈ W, 1 / (p : ℝ) + t * Real.exp t * (1 + (Real.log 4 + 4) / Real.log z)
          + Real.exp (2 * t) * ∑ p ∈ W, 1 / (p : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hY0.le
          apply Real.exp_le_exp.mpr
          rw [← hηdef]
          linarith

end RNS.BandSmoothCount

#print axioms RNS.BandSmoothCount.band_smooth_bound_step
