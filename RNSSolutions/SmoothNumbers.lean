/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.SmoothNumbers.Conclusions
import RNSSolutions.Shared.SurvivorFacts
import Mathlib

/-!
# Proofs for SmoothNumbers

Imports claims only, never other nodes' proofs. Rests on no other node.

Idea. Rankin: each counted number is at most `x`, so `x / n` to the power `α`
is at least one; sum these. The sum of `n` to the minus `α` over the smooth
numbers is at most the product over the wheels of the geometric series: add
the wheels one at a time, and split each smooth number into the power of the
new wheel it contains and the rest (unique by factorization), whose prime
factors are the old wheels.

Lower bound: a set of distinct wheels has a product whose prime factors are
exactly that set (Mathlib's `Nat.primeFactors_prod`), so different sets give
different products, each at most `y` to the size of the set.

Recurrence: split by whether the new wheel divides the number, as in
Legendre's recurrence.
-/

namespace RNS.SmoothNumbers

/-- **Routine.** Being built from the wheels up to x: between 1 and x, with every prime factor among
the wheels. -/
private theorem mem_factored {W : Finset Nat} {x n : Nat} :
    n ∈ factored_upto W x ↔ (1 ≤ n ∧ n ≤ x) ∧ n.primeFactors ⊆ W := by
  simp only [factored_upto, Finset.mem_filter, Finset.mem_Icc]

/-! ## The recurrence -/

/-- The claim `smooth_buchstab`. -/
theorem smooth_buchstab_holds : smooth_buchstab := by
  -- Take wheels W, a new prime p and a bound x.
  intro W p x hp hpW
  -- p is positive.
  have hp0 : 0 < p := hp.pos
  -- Split the numbers built from W ∪ {p} into those p divides and those it does not.
  have hsplit : ((factored_upto (insert p W) x).filter (fun n => p ∣ n)).card +
      ((factored_upto (insert p W) x).filter (fun n => ¬ p ∣ n)).card =
        (factored_upto (insert p W) x).card :=
    Finset.card_filter_add_card_filter_not _
  -- Those p does not divide are exactly the numbers built from W.
  have h1 : (factored_upto (insert p W) x).filter (fun n => ¬ p ∣ n) = factored_upto W x := by
    ext n
    simp only [Finset.mem_filter, mem_factored]
    constructor
    · rintro ⟨⟨hn, hsub⟩, hpn⟩
      refine ⟨hn, fun r hr => ?_⟩
      rcases Finset.mem_insert.mp (hsub hr) with h | h
      · rw [h] at hr
        exact absurd (Nat.dvd_of_mem_primeFactors hr) hpn
      · exact h
    · rintro ⟨hn, hsub⟩
      refine ⟨⟨hn, hsub.trans (Finset.subset_insert p W)⟩, fun hpn => hpW (hsub ?_)⟩
      have hn1 := hn.1
      exact Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  -- Those p divides match the numbers built from W ∪ {p} up to x/p (divide by p / multiply by p):
  have h2 : ((factored_upto (insert p W) x).filter (fun n => p ∣ n)).card =
      (factored_upto (insert p W) (x / p)).card := by
    apply Finset.card_nbij' (fun n => n / p) (fun m => p * m)
    -- a multiple p m gives m, which is between 1 and x/p and built from the same wheels;
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, mem_factored] at hn ⊢
      obtain ⟨⟨⟨hn1, hnx⟩, hsub⟩, hpn⟩ := hn
      obtain ⟨m, rfl⟩ := hpn
      rw [Nat.mul_div_cancel_left m hp0]
      have hm0 : m ≠ 0 := by rintro rfl; simp at hn1
      refine ⟨⟨by omega, (Nat.le_div_iff_mul_le hp0).mpr (by rw [mul_comm]; exact hnx)⟩, ?_⟩
      rw [Nat.primeFactors_mul hp.ne_zero hm0] at hsub
      exact fun r hr => hsub (Finset.mem_union_right _ hr)
    -- an m up to x/p gives p m, which is between 1 and x and still built from W ∪ {p};
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, mem_factored] at hm ⊢
      obtain ⟨⟨hm1, hmx⟩, hsub⟩ := hm
      have hm0 : m ≠ 0 := by omega
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right p m⟩
      · have := Nat.mul_pos hp0 hm1
        omega
      · have := (Nat.le_div_iff_mul_le hp0).mp hmx
        rw [mul_comm]; exact this
      · intro r hr
        rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors] at hr
        rcases Finset.mem_union.mp hr with h | h
        · rw [Finset.mem_singleton.mp h]; exact Finset.mem_insert_self p W
        · exact hsub h
    -- dividing and multiplying undo each other.
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter] at hn
      show p * (n / p) = n
      exact Nat.mul_div_cancel' hn.2
    · intro m _
      show p * m / p = m
      exact Nat.mul_div_cancel_left m hp0
  -- Put the parts together.
  rw [← h1, ← h2]
  omega

/-! ## The lower bound -/

/-- The claim `smooth_count_lower`. -/
theorem smooth_count_lower_holds : smooth_count_lower := by
  -- Take wheels each at most y, with y^u ≤ x.
  intro W y u x hW hWy hy hyx
  -- Grouped by size j, the sets of at most u wheels number the sum over j ≤ u of (number of wheels
  -- choose j) (shared `SurvivorFacts.sum_filter_card_le_eq`).
  have hcount : (W.powerset.filter (fun D => D.card ≤ u)).card =
      ∑ j ∈ Finset.range (u + 1), W.card.choose j := by
    rw [Finset.card_eq_sum_ones (W.powerset.filter (fun D => D.card ≤ u)),
      RNS.SurvivorFacts.sum_filter_card_le_eq (f := fun _ => 1)]
    simp only [smul_eq_mul, mul_one]
  rw [← hcount]
  -- Send each set to the product of its wheels.
  apply Finset.card_le_card_of_injOn (fun D => ∏ p ∈ D, p)
  -- That product is built from the wheels and lies between 1 and x:
  · intro D hD
    have hD' := Finset.mem_filter.mp (Finset.mem_coe.mp hD)
    have hDW : D ⊆ W := Finset.mem_powerset.mp hD'.1
    have hDp : ∀ p ∈ D, p.Prime := fun p hp => hW p (hDW hp)
    rw [Finset.mem_coe, mem_factored]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    -- it is at least 1 (no factor is 0),
    · exact Nat.one_le_iff_ne_zero.mpr
        (Finset.prod_ne_zero_iff.mpr fun p hp => (hDp p hp).ne_zero)
    -- at most y^(size) ≤ y^u ≤ x,
    · calc ∏ p ∈ D, p ≤ y ^ D.card :=
            Finset.prod_le_pow_card D (fun p => p) y (fun p hp => hWy p (hDW hp))
        _ ≤ y ^ u := Nat.pow_le_pow_right hy hD'.2
        _ ≤ x := hyx
    -- and its prime factors are the set itself.
    · rw [Nat.primeFactors_prod hDp]
      exact hDW
  -- Different sets give different products (the prime factors recover the set).
  · intro D hD E hE hDE
    have hD' := Finset.mem_filter.mp (Finset.mem_coe.mp hD)
    have hE' := Finset.mem_filter.mp (Finset.mem_coe.mp hE)
    have hDp : ∀ p ∈ D, p.Prime := fun p hp => hW p (Finset.mem_powerset.mp hD'.1 hp)
    have hEp : ∀ p ∈ E, p.Prime := fun p hp => hW p (Finset.mem_powerset.mp hE'.1 hp)
    have hDE' : ∏ p ∈ D, p = ∏ p ∈ E, p := hDE
    have h := congrArg Nat.primeFactors hDE'
    rwa [Nat.primeFactors_prod hDp, Nat.primeFactors_prod hEp] at h

/-! ## Rankin's bound -/

/-- **Routine.** For n between 1 and x, x^α × n^(−α) is at least 1. -/
private theorem one_le_term {x n : Nat} {α : ℝ} (hα : 0 < α) (hn : 1 ≤ n) (hnx : n ≤ x) :
    (1 : ℝ) ≤ (x : ℝ) ^ α * (n : ℝ) ^ (-α) := by
  -- n is positive,
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- so n^α ≤ x^α,
  have hle : (n : ℝ) ^ α ≤ (x : ℝ) ^ α :=
    Real.rpow_le_rpow hn0.le (by exact_mod_cast hnx) hα.le
  -- and n^α is positive; divide.
  have hpos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 α
  rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, one_le_div hpos]
  exact hle

/-- **Routine.** `n ↦ n^(−α)`, as a function that turns products into products. -/
private noncomputable def rpowNeg (α : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-α)
  map_one' := by simp
  map_mul' a b := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)

/-- **Routine.** What `rpowNeg` does to a number. -/
private theorem rpowNeg_apply (α : ℝ) (n : ℕ) : rpowNeg α n = (n : ℝ) ^ (-α) := rfl

/-- **Key.** Rankin's sum: the sum of n^(−α) over the numbers built from the wheels is at most the
product of 1/(1 − p^(−α)). The whole sum over all numbers built from the wheels is that product
(Mathlib's Euler product,
`EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric`), and its terms are
not negative. -/
private theorem sum_le_prod (W : Finset Nat) (x : Nat) (α : ℝ) (hW : ∀ p ∈ W, p.Prime)
    (hα : 0 < α) :
    ∑ n ∈ factored_upto W x, (n : ℝ) ^ (-α) ≤ ∏ p ∈ W, (1 - (p : ℝ) ^ (-α))⁻¹ := by
  -- p^(−α) is below 1 at every prime,
  have hnorm : ∀ {p : ℕ}, p.Prime → ‖rpowNeg α p‖ < 1 := fun {p} hp => by
    rw [rpowNeg_apply, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  -- so the terms over all numbers built from the wheels add up to the product (all wheels prime).
  have hsum : HasSum ((Nat.factoredNumbers W).indicator (rpowNeg α))
      (∏ p ∈ W with p.Prime, (1 - rpowNeg α p)⁻¹) :=
    hasSum_subtype_iff_indicator.1
      (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hnorm W).2
  rw [Finset.filter_true_of_mem hW] at hsum
  calc ∑ n ∈ factored_upto W x, (n : ℝ) ^ (-α)
      -- Each number counted is built from the wheels,
      = ∑ n ∈ factored_upto W x, (Nat.factoredNumbers W).indicator (rpowNeg α) n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [mem_factored] at hn
        rw [Set.indicator_of_mem (Nat.mem_factoredNumbers_of_primeFactors_subset
          (by omega) hn.2), rpowNeg_apply]
    -- so the sum is part of the whole sum, whose terms are not negative.
    _ ≤ ∏ p ∈ W, (1 - rpowNeg α p)⁻¹ :=
        sum_le_hasSum _ (fun n _ => Set.indicator_nonneg (fun m _ => by
          rw [rpowNeg_apply]
          exact Real.rpow_nonneg (Nat.cast_nonneg m) _) n) hsum
    _ = ∏ p ∈ W, (1 - (p : ℝ) ^ (-α))⁻¹ := by simp only [rpowNeg_apply]

/-- The claim `rankin_upper` (Rankin). -/
theorem rankin_upper_holds : rankin_upper := by
  intro W x α hW hα
  -- x^α is not negative.
  have hxα : 0 ≤ (x : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg x) α
  -- Count each number as 1,
  calc ((factored_upto W x).card : ℝ) = ∑ n ∈ factored_upto W x, (1 : ℝ) := by simp
    -- bound each 1 by x^α × n^(−α),
    _ ≤ ∑ n ∈ factored_upto W x, (x : ℝ) ^ α * (n : ℝ) ^ (-α) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [mem_factored] at hn
        exact one_le_term hα hn.1.1 hn.1.2
    -- pull out x^α,
    _ = (x : ℝ) ^ α * ∑ n ∈ factored_upto W x, (n : ℝ) ^ (-α) := by rw [Finset.mul_sum]
    -- and bound the sum by the product (lemma above).
    _ ≤ (x : ℝ) ^ α * ∏ p ∈ W, (1 - (p : ℝ) ^ (-α))⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_le_prod W x α hW hα) hxα

#print axioms RNS.SmoothNumbers.rankin_upper_holds
#print axioms RNS.SmoothNumbers.smooth_count_lower_holds
#print axioms RNS.SmoothNumbers.smooth_buchstab_holds

end RNS.SmoothNumbers
