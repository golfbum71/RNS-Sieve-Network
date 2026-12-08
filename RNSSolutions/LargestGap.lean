/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib
import RNSNetwork.Nodes.LargestGap.Conclusions
import RNSNetwork.Nodes.UniformSubdivision.Conclusions

/-!
# Proofs for LargestGap

Imports claims only, never other nodes' proofs. `largest_gap_add_wheel` is a
step taking two claims of `UniformSubdivision` as named hypotheses: frozen
wheels repeat (to get the new share) and one wheel removed (Meissel's
identity: the new count is the old count less the old count at the point
divided by the new prime).

Upper side, at a whole number `n`: let `b` be the first survivor of the old
wheels above `n / p`, and `r` how far `n` sits below `p * b`.
* Bound A: the old gap at `n / p` is at least `-D` plus `r` times the share
  over `p` (the gap only falls between survivors), so the new gap is at most
  `2 * D - r * share / p`.
* Bound B: the new count only grows up to `p * b`, where the subtracted old
  count has just jumped up by one at the survivor `b`; so the new gap is at most
  `2 * D - 1 + r * share * (p - 1) / p`.
If `r * share` is at least 1, A gives `2 * D - 1 / p`; otherwise B does.
Lower side, just before `n + 1`: the same with the last survivor at or below
`n / p` (and directly when `n` is below `p`, using that the bound is at least
one half).
-/

namespace RNS.LargestGap

open RNS

/-- The survivors up to `n`, as a rational number. -/
private def cnt (W : Finset ℕ) (n : ℕ) : ℚ := ((survivors_upto W n).card : ℚ)

private theorem surv_sub (W : Finset ℕ) {m n : ℕ} (h : m ≤ n) :
    survivors_upto W m ⊆ survivors_upto W n := by
  intro k hk
  simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
  exact ⟨⟨hk.1.1, le_trans hk.1.2 h⟩, hk.2⟩

private theorem cnt_mono (W : Finset ℕ) {m n : ℕ} (h : m ≤ n) : cnt W m ≤ cnt W n := by
  unfold cnt
  exact_mod_cast Finset.card_le_card (surv_sub W h)

private theorem cnt_zero (W : Finset ℕ) : cnt W 0 = 0 := by
  have h : survivors_upto W 0 ⊆ ∅ := by
    intro k hk
    simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hk
    have := hk.1
    omega
  unfold cnt
  rw [Finset.subset_empty.mp h, Finset.card_empty]
  simp

/-- At a survivor the count jumps up by one. -/
private theorem cnt_succ_of_surv (W : Finset ℕ) (b : ℕ) (hb : ∀ q ∈ W, ¬ q ∣ b + 1) :
    cnt W (b + 1) = cnt W b + 1 := by
  have h : survivors_upto W (b + 1) = insert (b + 1) (survivors_upto W b) := by
    ext k
    simp only [survivors_upto, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hk : k = b + 1
      · exact Or.inl hk
      · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨by omega, le_refl _⟩, hb⟩
      · exact ⟨⟨h1, by omega⟩, h3⟩
  have hnot : b + 1 ∉ survivors_upto W b := by
    intro hk
    simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hk
    have := hk.1.2
    omega
  unfold cnt
  rw [h, Finset.card_insert_of_notMem hnot]
  push_cast
  ring

/-- With no survivor strictly after `lo` up to `hi`, the counts agree. -/
private theorem cnt_eq_of_gap (W : Finset ℕ) {lo hi : ℕ} (hle : lo ≤ hi)
    (hno : ∀ k, lo < k → k ≤ hi → ¬ ∀ q ∈ W, ¬ q ∣ k) : cnt W lo = cnt W hi := by
  have h : survivors_upto W lo = survivors_upto W hi := by
    ext k
    simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hk : k ≤ lo
      · exact ⟨⟨h1, hk⟩, h3⟩
      · exact absurd h3 (hno k (by omega) h2)
  unfold cnt
  rw [h]

private theorem share_nonneg (W : Finset ℕ) : 0 ≤ share W := by
  unfold share
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Adding one wheel at most doubles the largest gap, minus one over the new
prime**, as a step from `UniformSubdivision.frozen_wheels_repeat` and
`UniformSubdivision.one_wheel_removed`. -/
theorem largest_gap_add_wheel_step
    (hF : RNS.UniformSubdivision.frozen_wheels_repeat)
    (hO : RNS.UniformSubdivision.one_wheel_removed) : largest_gap_add_wheel := by
  intro W p D hp hW hpW hD0
  classical
  have hD : ∀ n : ℕ, cnt W n - (n : ℚ) * share W ≤ D ∧
      -D ≤ cnt W n - ((n : ℚ) + 1) * share W := hD0
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hp0 : (p : ℚ) ≠ 0 := ne_of_gt hppos
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hPpos : 0 < W.prod id := Finset.prod_pos (fun q hq => (hW q hq).pos)
  have hP0 : ((W.prod id : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hPpos.ne'
  have one_surv : ∀ w ∈ W, ¬ w ∣ 0 + 1 := by
    intro w hw h
    exact (hW w hw).one_lt.ne' (Nat.dvd_one.mp h)
  -- Meissel's identity, as rational numbers
  have hM : ∀ n : ℕ, cnt (insert p W) n = cnt W n - cnt W (n / p) := by
    intro n
    unfold cnt
    rw [hO W p n hp hW hpW, Nat.cast_sub (Finset.card_le_card (surv_sub W (Nat.div_le_self n p)))]
  -- the new share
  have hshare : share (insert p W) = share W * ((p : ℚ) - 1) / p := by
    have hprod : (insert p W).prod id = p * W.prod id := Finset.prod_insert hpW
    have h1 : ((survivors_upto (insert p W) (p * W.prod id)).card : ℚ)
        = cnt W (p * W.prod id) - cnt W (W.prod id) := by
      have := hM (p * W.prod id)
      rw [Nat.mul_div_cancel_left _ hp.pos] at this
      exact this
    have h2 : cnt W (p * W.prod id) = p * cnt W (W.prod id) := by
      have := hF W p 0
      rw [Nat.add_zero] at this
      have hz := cnt_zero W
      unfold cnt at hz ⊢
      rw [this]
      push_cast
      rw [hz]
      ring
    unfold share
    rw [hprod, h1, h2]
    unfold cnt
    push_cast
    field_simp
  -- the next survivor above any point
  have hex : ∀ q : ℕ, ∃ b, q + 1 ≤ b ∧ ∀ w ∈ W, ¬ w ∣ b := by
    intro q
    refine ⟨W.prod id * (q + 1) + 1, Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ hPpos), ?_⟩
    intro w hw hdvd
    have hwP : w ∣ W.prod id * (q + 1) :=
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hw) (q + 1)
    have h1 : w ∣ 1 := (Nat.dvd_add_right hwP).mp hdvd
    exact (hW w hw).one_lt.ne' (Nat.dvd_one.mp h1)
  have hs0 := share_nonneg W
  unfold gap_bound
  intro n
  show cnt (insert p W) n - (n : ℚ) * share (insert p W) ≤ 2 * D - 1 / (p : ℚ) ∧
    -(2 * D - 1 / (p : ℚ)) ≤ cnt (insert p W) n - ((n : ℚ) + 1) * share (insert p W)
  rw [hM n, hshare]
  have hdiv := Nat.div_add_mod n p
  have hmod := Nat.mod_lt n hp.pos
  have hpp : 0 < p := hp.pos
  generalize hqd : n / p = q at hdiv ⊢
  generalize hjd : n % p = j at hdiv hmod
  constructor
  · -- upper side
    obtain ⟨b, ⟨hb1, hb2⟩, hbmin⟩ : ∃ b, (q + 1 ≤ b ∧ ∀ w ∈ W, ¬ w ∣ b) ∧
        ∀ k, q < k → k < b → ¬ ∀ w ∈ W, ¬ w ∣ k :=
      ⟨Nat.find (hex q), Nat.find_spec (hex q),
        fun k h1 h2 hk => absurd (Nat.find_min' (hex q) ⟨by omega, hk⟩) (by omega)⟩
    obtain ⟨b0, rfl⟩ : ∃ b0, b = b0 + 1 := ⟨b - 1, by omega⟩
    have hq_eq : cnt W q = cnt W b0 :=
      cnt_eq_of_gap W (by omega) (fun k h1 h2 => hbmin k h1 (by omega))
    have hjump : cnt W (b0 + 1) = cnt W b0 + 1 := cnt_succ_of_surv W b0 hb2
    have hmul : p * (q + 1) ≤ p * (b0 + 1) := Nat.mul_le_mul_left p hb1
    have hnle : n ≤ p * (b0 + 1) := by nlinarith
    obtain ⟨r, hr⟩ : ∃ r, p * (b0 + 1) = n + r := Nat.exists_eq_add_of_le hnle
    have hrq : (p : ℚ) * ((b0 : ℚ) + 1) = n + r := by exact_mod_cast hr
    have h1 := (hD n).1
    have h3 := (hD b0).2
    have h4 := (hD (p * (b0 + 1))).1
    push_cast at h4
    have h6 : cnt (insert p W) n ≤ cnt (insert p W) (p * (b0 + 1)) := cnt_mono _ hnle
    rw [hM n, hM (p * (b0 + 1)), Nat.mul_div_cancel_left _ hp.pos, hjump, hqd] at h6
    rw [hq_eq]
    have idA : cnt W n - cnt W b0 - (n : ℚ) * (share W * ((p : ℚ) - 1) / p)
        = (cnt W n - (n : ℚ) * share W) - (cnt W b0 - ((b0 : ℚ) + 1) * share W)
          - (r : ℚ) * share W / p := by
      have en : (n : ℚ) = p * ((b0 : ℚ) + 1) - r := by linear_combination -hrq
      rw [en]
      field_simp
      ring
    have idB : cnt W (p * (b0 + 1)) - (cnt W b0 + 1) - (n : ℚ) * (share W * ((p : ℚ) - 1) / p)
        = (cnt W (p * (b0 + 1)) - (p : ℚ) * ((b0 : ℚ) + 1) * share W)
          - (cnt W b0 - ((b0 : ℚ) + 1) * share W) - 1
          + (r : ℚ) * share W * ((p : ℚ) - 1) / p := by
      have en : (n : ℚ) = p * ((b0 : ℚ) + 1) - r := by linear_combination -hrq
      rw [en]
      field_simp
      ring
    have hA : cnt W n - cnt W b0 - (n : ℚ) * (share W * ((p : ℚ) - 1) / p)
        ≤ 2 * D - (r : ℚ) * share W / p := by
      rw [idA]; linarith
    have hB : cnt W n - cnt W b0 - (n : ℚ) * (share W * ((p : ℚ) - 1) / p)
        ≤ 2 * D - 1 + (r : ℚ) * share W * ((p : ℚ) - 1) / p := by
      have : cnt W n - cnt W b0 - (n : ℚ) * (share W * ((p : ℚ) - 1) / p)
          ≤ cnt W (p * (b0 + 1)) - (cnt W b0 + 1) - (n : ℚ) * (share W * ((p : ℚ) - 1) / p) := by
        linarith
      rw [idB] at this
      linarith
    by_cases hT : 1 ≤ (r : ℚ) * share W
    · have h7 : 0 ≤ ((r : ℚ) * share W - 1) / p := div_nonneg (by linarith) hppos.le
      have h8 : ((r : ℚ) * share W - 1) / p = (r : ℚ) * share W / p - 1 / p := sub_div _ _ _
      linarith
    · have h7 : 0 ≤ (1 - (r : ℚ) * share W) * ((p : ℚ) - 1) / p :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) hppos.le
      have h8 : 2 * D - 1 + (r : ℚ) * share W * ((p : ℚ) - 1) / p
          = 2 * D - 1 / p - (1 - (r : ℚ) * share W) * ((p : ℚ) - 1) / p := by
        field_simp
        ring
      linarith
  · -- lower side
    have hhalf : 1 ≤ 2 * D := by
      have a1 := (hD 1).1
      have a0 := (hD 0).2
      have c1 : cnt W (0 + 1) = cnt W 0 + 1 := cnt_succ_of_surv W 0 one_surv
      rw [cnt_zero] at c1 a0
      simp only [zero_add] at c1
      rw [c1] at a1
      push_cast at a1 a0
      linarith
    have hpinv : 1 / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    by_cases hq0 : q = 0
    · rw [hq0, cnt_zero]
      have g1 := (hD n).2
      have idq : cnt W n - 0 - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p)
          = (cnt W n - ((n : ℚ) + 1) * share W) + ((n : ℚ) + 1) * share W / p := by
        field_simp
        ring
      have hnn : 0 ≤ ((n : ℚ) + 1) * share W / p :=
        div_nonneg (mul_nonneg (by positivity) hs0) hppos.le
      rw [idq]
      linarith
    · have hq1 : 1 ≤ q := by omega
      obtain ⟨a, ⟨ha1, ha2⟩, ha_le, hamax⟩ : ∃ a, (1 ≤ a ∧ ∀ w ∈ W, ¬ w ∣ a) ∧ a ≤ q ∧
          ∀ k, a < k → k ≤ q → ¬ (1 ≤ k ∧ ∀ w ∈ W, ¬ w ∣ k) :=
        ⟨Nat.findGreatest (fun k => 1 ≤ k ∧ ∀ w ∈ W, ¬ w ∣ k) q,
          Nat.findGreatest_spec (P := fun k => 1 ≤ k ∧ ∀ w ∈ W, ¬ w ∣ k) hq1
            ⟨le_refl 1, one_surv⟩,
          Nat.findGreatest_le _,
          fun k hk1 hk2 => Nat.findGreatest_is_greatest
            (P := fun k => 1 ≤ k ∧ ∀ w ∈ W, ¬ w ∣ k) hk1 hk2⟩
      obtain ⟨a0, rfl⟩ : ∃ a0, a = a0 + 1 := ⟨a - 1, by omega⟩
      have hq_eq : cnt W q = cnt W (a0 + 1) :=
        (cnt_eq_of_gap W ha_le (fun k h1 h2 hk => hamax k h1 h2 ⟨by omega, hk⟩)).symm
      have hjump : cnt W (a0 + 1) = cnt W a0 + 1 := cnt_succ_of_surv W a0 ha2
      have hm_div : (p * a0 + (p - 1)) / p = a0 := by
        rw [Nat.add_comm (p * a0) (p - 1), Nat.add_mul_div_left _ _ hp.pos,
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmul : p * (a0 + 1) ≤ p * q := Nat.mul_le_mul_left p ha_le
      have hp1 := hp.one_le
      have hlt : p * a0 + (p - 1) < p * a0 + p := Nat.add_lt_add_left (Nat.sub_lt hpp one_pos) _
      have hm_le_n : p * a0 + (p - 1) ≤ n := by nlinarith
      have hle1 : p * (a0 + 1) ≤ n + 1 := by nlinarith
      obtain ⟨r, hr⟩ : ∃ r, n + 1 = p * (a0 + 1) + r := Nat.exists_eq_add_of_le hle1
      have hrq : (p : ℚ) * ((a0 : ℚ) + 1) + r = n + 1 := by exact_mod_cast hr.symm
      have g1 := (hD n).2
      have g3 := (hD (a0 + 1)).1
      push_cast at g3
      have g4 := (hD (p * a0 + (p - 1))).2
      have hmcast : ((p * a0 + (p - 1) : ℕ) : ℚ) + 1 = (p : ℚ) * ((a0 : ℚ) + 1) := by
        push_cast [Nat.cast_sub hp1]
        ring
      rw [hmcast] at g4
      have g6 : cnt (insert p W) (p * a0 + (p - 1)) ≤ cnt (insert p W) n := cnt_mono _ hm_le_n
      rw [hM (p * a0 + (p - 1)), hM n, hm_div, hqd, hq_eq] at g6
      rw [hq_eq]
      have idA : cnt W n - cnt W (a0 + 1) - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p)
          = (cnt W n - ((n : ℚ) + 1) * share W) - (cnt W (a0 + 1) - ((a0 : ℚ) + 1) * share W)
            + (r : ℚ) * share W / p := by
        have en : (n : ℚ) + 1 = p * ((a0 : ℚ) + 1) + r := by linear_combination -hrq
        rw [en]
        field_simp
        ring
      have idB : cnt W (p * a0 + (p - 1)) - cnt W a0
            - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p)
          = (cnt W (p * a0 + (p - 1)) - (p : ℚ) * ((a0 : ℚ) + 1) * share W)
            - ((cnt W a0 + 1) - ((a0 : ℚ) + 1) * share W) + 1
            - (r : ℚ) * share W * ((p : ℚ) - 1) / p := by
        have en : (n : ℚ) + 1 = p * ((a0 : ℚ) + 1) + r := by linear_combination -hrq
        rw [en]
        field_simp
        ring
      rw [hjump] at g3
      have hA : -2 * D + (r : ℚ) * share W / p
          ≤ cnt W n - cnt W (a0 + 1) - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p) := by
        rw [idA, hjump]; linarith
      have hB : -2 * D + 1 - (r : ℚ) * share W * ((p : ℚ) - 1) / p
          ≤ cnt W n - cnt W (a0 + 1) - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p) := by
        have : cnt W (p * a0 + (p - 1)) - cnt W a0
              - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p)
            ≤ cnt W n - cnt W (a0 + 1) - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p) := by
          linarith
        rw [idB] at this
        linarith
      by_cases hT : 1 ≤ (r : ℚ) * share W
      · have h7 : 0 ≤ ((r : ℚ) * share W - 1) / p := div_nonneg (by linarith) hppos.le
        have h8 : ((r : ℚ) * share W - 1) / p = (r : ℚ) * share W / p - 1 / p := sub_div _ _ _
        linarith
      · have h7 : 0 ≤ (1 - (r : ℚ) * share W) * ((p : ℚ) - 1) / p :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) hppos.le
        have h8 : -2 * D + 1 - (r : ℚ) * share W * ((p : ℚ) - 1) / p
            = -(2 * D - 1 / p) + (1 - (r : ℚ) * share W) * ((p : ℚ) - 1) / p := by
          field_simp
          ring
        linarith

end RNS.LargestGap

#print axioms RNS.LargestGap.largest_gap_add_wheel_step
