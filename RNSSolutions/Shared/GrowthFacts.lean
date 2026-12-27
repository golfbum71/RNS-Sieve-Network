/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib

/-!
# Growth facts shared by several proofs

Two routine facts that more than one node's proof needs. This file is not a
node, holds no claims and draws no arrows.

* `tendsto_natCast_div_log_pow_atTop`: N over any power of log N grows
  without bound.
* `infinite_of_tendsto_count`: a set of whole numbers is infinite when some
  count of its members grows without bound.
-/

namespace RNS.GrowthFacts

open Filter Topology

/-- **Routine.** N over the `k`-th power of log N grows without bound, for every `k`:
logarithms grow slower than any power. -/
theorem tendsto_natCast_div_log_pow_atTop (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) / Real.log N ^ k) atTop atTop := by
  -- First for real numbers.
  have hreal : Tendsto (fun x : ℝ => x / Real.log x ^ k) atTop atTop := by
    -- (log x)^k over x tends to 0,
    have hz : Tendsto (fun x : ℝ => Real.log x ^ k / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
    -- and it is positive from 1 on,
    have hpos : ∀ᶠ x : ℝ in atTop, Real.log x ^ k / x ∈ Set.Ioi (0 : ℝ) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hlog : 0 < Real.log x := Real.log_pos hx
      have hxpos : 0 < x := lt_trans one_pos hx
      exact Set.mem_Ioi.mpr (by positivity)
    -- so its reciprocal x / (log x)^k tends to infinity.
    have hinv := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, hpos⟩)
    have heq : ((fun y : ℝ => y⁻¹) ∘ fun x : ℝ => Real.log x ^ k / x)
        = fun x : ℝ => x / Real.log x ^ k := by
      funext x
      rw [Function.comp_apply, inv_div]
    rwa [heq] at hinv
  -- Restrict to whole numbers.
  exact hreal.comp tendsto_natCast_atTop_atTop

/-- **Routine.** A set `S` of whole numbers is infinite if a count `f` of its members
grows without bound: each value `f N` counts a finite set of members of `S`, and a
finite `S` would cap every such count at its own size. -/
theorem infinite_of_tendsto_count {S : Set ℕ} (f : ℕ → ℕ)
    (hf : ∀ N, ∃ s : Finset ℕ, f N = s.card ∧ ∀ n ∈ s, n ∈ S)
    (h : Tendsto (fun N => (f N : ℝ)) atTop atTop) : S.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  -- The count eventually passes the size of `S` plus one,
  obtain ⟨B, hB⟩ := eventually_atTop.mp (tendsto_atTop.mp h ((hfin.toFinset.card : ℝ) + 1))
  -- but at `B` it counts members of `S` only.
  obtain ⟨s, hs, hsS⟩ := hf B
  have hbound : s.card ≤ hfin.toFinset.card :=
    Finset.card_le_card fun n hn => hfin.mem_toFinset.mpr (hsS n hn)
  have h1 := hB B le_rfl
  rw [hs] at h1
  have h2 : (s.card : ℝ) ≤ hfin.toFinset.card := by exact_mod_cast hbound
  linarith

end RNS.GrowthFacts
