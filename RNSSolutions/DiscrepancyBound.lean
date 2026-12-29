/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib
import RNSNetwork.Nodes.DiscrepancyBound.Conclusions
import RNSNetwork.Nodes.UniformSubdivision.Conclusions
import RNSNetwork.Nodes.BuchstabIdentity.Conclusions

/-!
# Proofs for DiscrepancyBound

Imports claims only, never other nodes' proofs. `discrepancy_bound_insert` is a
step taking two claims as named hypotheses: UniformSubdivision's
`frozen_wheels_repeat` (to get the new share) and BuchstabIdentity's
`legendre_phi_recurrence` (Meissel's identity: the new count is the old count
less the old count at the point divided by the new prime).

Upper side, at a whole number `n`: let `b` be the first survivor of the old
wheels above `n / p`, and `r` how far `n` sits below `p * b`.
* Bound A: the old discrepancy at `n / p` is at least `-D` plus `r` times the share
  over `p` (the discrepancy only falls between survivors), so the new discrepancy is at most
  `2 * D - r * share / p`.
* Bound B: the new count only grows up to `p * b`, where the subtracted old
  count has just jumped up by one at the survivor `b`; so the new discrepancy is at most
  `2 * D - 1 + r * share * (p - 1) / p`.
If `r * share` is at least 1, A gives `2 * D - 1 / p`; otherwise B does.
Lower side, just before `n + 1`: the same with the last survivor at or below
`n / p` (and directly when `n` is below `p`, using that the bound is at least
one half).
-/

namespace RNS.DiscrepancyBound

open RNS

/-- The survivors up to `n`, as a rational number. -/
private def count_upto (W : Finset ℕ) (n : ℕ) : ℚ := ((survivors_upto W n).card : ℚ)

/-- **Routine.** Unfolding `count_upto`. -/
private theorem count_upto_def (W : Finset ℕ) (n : ℕ) :
    ((survivors_upto W n).card : ℚ) = count_upto W n := rfl

/-- **Routine.** Survivors up to a smaller point are among the survivors up to a larger one. -/
private theorem survivors_upto_mono (W : Finset ℕ) {m n : ℕ} (h : m ≤ n) :
    survivors_upto W m ⊆ survivors_upto W n :=
  Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h)

/-- **Routine.** The count only grows. -/
private theorem count_upto_mono (W : Finset ℕ) {m n : ℕ} (h : m ≤ n) :
    count_upto W m ≤ count_upto W n := by
  unfold count_upto
  exact_mod_cast Finset.card_le_card (survivors_upto_mono W h)

/-- **Routine.** Nothing survives up to 0. -/
private theorem count_upto_zero (W : Finset ℕ) : count_upto W 0 = 0 := by
  -- (The range 1 … 0 is empty.)
  have h : survivors_upto W 0 ⊆ ∅ := by
    intro k hk
    simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hk
    have := hk.1
    omega
  unfold count_upto
  rw [Finset.subset_empty.mp h, Finset.card_empty]
  simp

/-- At a survivor the count jumps up by one. -/
private theorem count_upto_succ_of_surv (W : Finset ℕ) (b : ℕ)
    (hb : ∀ q ∈ W, ¬ q ∣ b + 1) :
    count_upto W (b + 1) = count_upto W b + 1 := by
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
      -- b + 1 was not counted before (it is past b).
      · exact ⟨⟨h1, by omega⟩, h3⟩
  have hnot : b + 1 ∉ survivors_upto W b := by
    intro hk
    simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hk
    have := hk.1.2
    omega
  unfold count_upto
  rw [h, Finset.card_insert_of_notMem hnot]
  push_cast
  ring

/-- With no survivor strictly after `lo` up to `hi`, the counts agree. -/
private theorem count_upto_eq_of_gap (W : Finset ℕ) {lo hi : ℕ} (hle : lo ≤ hi)
    (hno : ∀ k, lo < k → k ≤ hi → ¬ ∀ q ∈ W, ¬ q ∣ k) :
    -- Same survivors: anything counted up to `hi` but not `lo` would be a survivor in between.
    count_upto W lo = count_upto W hi := by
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
  unfold count_upto
  rw [h]

/-- **Routine.** The share is at least 0. -/
private theorem share_nonneg (W : Finset ℕ) : 0 ≤ share W := by
  unfold share
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- **Step (upper side).** With `q = n / p` and the old discrepancy bound `D`, the new
discrepancy at `n` is at most `2 * D - 1 / p`.

Roadmap: take the first old survivor `b0 + 1` above `q` and let `r` be how far
`n` sits below `p * (b0 + 1)`. Bound A uses the old discrepancy at `n` and at `b0`;
Bound B uses that the new count only grows up to `p * (b0 + 1)`. One of the two
gives the result, according to whether `r` times the share is at least 1. -/
private theorem upper_side (W : Finset ℕ) (p : ℕ) (D : ℚ) (hp : p.Prime)
    (hD : ∀ n : ℕ, count_upto W n - (n : ℚ) * share W ≤ D ∧
      -D ≤ count_upto W n - ((n : ℚ) + 1) * share W)
    (hM : ∀ n : ℕ, count_upto (insert p W) n = count_upto W n - count_upto W (n / p))
    (hex : ∀ q : ℕ, ∃ b, q + 1 ≤ b ∧ ∀ w ∈ W, ¬ w ∣ b)
    (n q j : ℕ) (hqd : n / p = q) (hdiv : p * q + j = n) (hmod : j < p) :
    count_upto W n - count_upto W q - (n : ℚ) * (share W * ((p : ℚ) - 1) / p)
      ≤ 2 * D - 1 / (p : ℚ) := by
  classical
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  -- the first old survivor `b` above `q`, with no survivor strictly between
  obtain ⟨b, ⟨hb1, hb2⟩, hbmin⟩ : ∃ b, (q + 1 ≤ b ∧ ∀ w ∈ W, ¬ w ∣ b) ∧
      ∀ k, q < k → k < b → ¬ ∀ w ∈ W, ¬ w ∣ k :=
    ⟨Nat.find (hex q), Nat.find_spec (hex q),
      fun k h1 h2 hk => absurd (Nat.find_min' (hex q) ⟨by omega, hk⟩) (by omega)⟩
  -- write `b` as `b0 + 1`
  obtain ⟨b0, rfl⟩ : ∃ b0, b = b0 + 1 := ⟨b - 1, by omega⟩
  -- the old count is flat from `q` to `b0`, and jumps by one at `b0 + 1`
  have hq_eq : count_upto W q = count_upto W b0 :=
    count_upto_eq_of_gap W (by omega) (fun k h1 h2 => hbmin k h1 (by omega))
  have hjump : count_upto W (b0 + 1) = count_upto W b0 + 1 := count_upto_succ_of_surv W b0 hb2
  -- `n` is at most `p * (b0 + 1)`; call the difference `r`
  have hmul : p * (q + 1) ≤ p * (b0 + 1) := Nat.mul_le_mul_left p hb1
  have hnle : n ≤ p * (b0 + 1) := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, p * (b0 + 1) = n + r := Nat.exists_eq_add_of_le hnle
  have hrq : (p : ℚ) * ((b0 : ℚ) + 1) = n + r := by exact_mod_cast hr
  -- the old discrepancy bounds used: at `n` (upper), at `b0` (lower), at `p * (b0 + 1)` (upper)
  have h1 := (hD n).1
  have h3 := (hD b0).2
  have h4 := (hD (p * (b0 + 1))).1
  push_cast at h4
  -- the new count only grows from `n` to `p * (b0 + 1)` (Meissel's identity at both ends)
  have h6 : count_upto (insert p W) n ≤ count_upto (insert p W) (p * (b0 + 1)) :=
    count_upto_mono _ hnle
  rw [hM n, hM (p * (b0 + 1)), Nat.mul_div_cancel_left _ hp.pos, hjump, hqd] at h6
  rw [hq_eq]
  -- **Routine.** The new discrepancy at `n`, through the old discrepancies at `n` and `b0`.
  have idA : count_upto W n - count_upto W b0 - (n : ℚ) * (share W * ((p : ℚ) - 1) / p)
      = (count_upto W n - (n : ℚ) * share W) - (count_upto W b0 - ((b0 : ℚ) + 1) * share W)
        - (r : ℚ) * share W / p := by
    have en : (n : ℚ) = p * ((b0 : ℚ) + 1) - r := by linear_combination -hrq
    rw [en]
    field_simp
    ring
  -- **Routine.** The same at `p * (b0 + 1)`, through the old discrepancies there and at `b0`.
  have idB : count_upto W (p * (b0 + 1)) - (count_upto W b0 + 1)
        - (n : ℚ) * (share W * ((p : ℚ) - 1) / p)
      = (count_upto W (p * (b0 + 1)) - (p : ℚ) * ((b0 : ℚ) + 1) * share W)
        - (count_upto W b0 - ((b0 : ℚ) + 1) * share W) - 1
        + (r : ℚ) * share W * ((p : ℚ) - 1) / p := by
    have en : (n : ℚ) = p * ((b0 : ℚ) + 1) - r := by linear_combination -hrq
    rw [en]
    field_simp
    ring
  -- Bound A
  have hA : count_upto W n - count_upto W b0 - (n : ℚ) * (share W * ((p : ℚ) - 1) / p)
      ≤ 2 * D - (r : ℚ) * share W / p := by
    rw [idA]; linarith
  -- Bound B
  have hB : count_upto W n - count_upto W b0 - (n : ℚ) * (share W * ((p : ℚ) - 1) / p)
      ≤ 2 * D - 1 + (r : ℚ) * share W * ((p : ℚ) - 1) / p := by
    have : count_upto W n - count_upto W b0 - (n : ℚ) * (share W * ((p : ℚ) - 1) / p)
        ≤ count_upto W (p * (b0 + 1)) - (count_upto W b0 + 1)
          - (n : ℚ) * (share W * ((p : ℚ) - 1) / p) := by
      linarith
    rw [idB] at this
    linarith
  -- choose the bound by whether `r` times the share is at least 1
  by_cases hT : 1 ≤ (r : ℚ) * share W
  · -- Bound A wins
    have h7 : 0 ≤ ((r : ℚ) * share W - 1) / p := div_nonneg (by linarith) hppos.le
    have h8 : ((r : ℚ) * share W - 1) / p = (r : ℚ) * share W / p - 1 / p := sub_div _ _ _
    linarith
  · -- Bound B wins
    have h7 : 0 ≤ (1 - (r : ℚ) * share W) * ((p : ℚ) - 1) / p :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hppos.le
    have h8 : 2 * D - 1 + (r : ℚ) * share W * ((p : ℚ) - 1) / p
        = 2 * D - 1 / p - (1 - (r : ℚ) * share W) * ((p : ℚ) - 1) / p := by
      field_simp
      ring
    linarith

/-- **Routine.** A bound `D` that holds at 0 and at 1 is at least one half: 1 survives every wheel,
so the count jumps by 1 between them while the share moves by one share in between, so the
two sides of the bound together give `1 ≤ 2 D`. -/
private theorem two_D_ge_one (W : Finset ℕ) (D : ℚ) (hW : ∀ q ∈ W, q.Prime)
    (hD : ∀ n : ℕ, count_upto W n - (n : ℚ) * share W ≤ D ∧
      -D ≤ count_upto W n - ((n : ℚ) + 1) * share W) : 1 ≤ 2 * D := by
  have one_surv : ∀ w ∈ W, ¬ w ∣ 0 + 1 := fun w hw h => (hW w hw).not_dvd_one h
  have a1 := (hD 1).1
  have a0 := (hD 0).2
  have c1 : count_upto W (0 + 1) = count_upto W 0 + 1 := count_upto_succ_of_surv W 0 one_surv
  rw [count_upto_zero] at c1 a0
  simp only [zero_add] at c1
  rw [c1] at a1
  push_cast at a1 a0
  linarith

/-- **Step (lower side, `q` at least 1).** Take the last old survivor `a0 + 1` at or below `q`
and let `r` be how far `n + 1` sits above `p * (a0 + 1)`; Bounds A and B mirror the upper
side. -/
private theorem lower_side_pos (W : Finset ℕ) (p : ℕ) (D : ℚ) (hp : p.Prime)
    (hW : ∀ q ∈ W, q.Prime)
    (hD : ∀ n : ℕ, count_upto W n - (n : ℚ) * share W ≤ D ∧
      -D ≤ count_upto W n - ((n : ℚ) + 1) * share W)
    (hM : ∀ n : ℕ, count_upto (insert p W) n = count_upto W n - count_upto W (n / p))
    (n q j : ℕ) (hqd : n / p = q) (hdiv : p * q + j = n) (hmod : j < p) (hq1 : 1 ≤ q) :
    -(2 * D - 1 / (p : ℚ))
      ≤ count_upto W n - count_upto W q - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p) := by
  classical
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hpp : 0 < p := hp.pos
  have hs0 := share_nonneg W
  -- 1 survives every wheel
  have one_surv : ∀ w ∈ W, ¬ w ∣ 0 + 1 := by
    intro w hw h
    exact (hW w hw).one_lt.ne' (Nat.dvd_one.mp h)
  -- the last old survivor `a` at or below `q`, with no survivor strictly between
  obtain ⟨a, ⟨ha1, ha2⟩, ha_le, hamax⟩ : ∃ a, (1 ≤ a ∧ ∀ w ∈ W, ¬ w ∣ a) ∧ a ≤ q ∧
      ∀ k, a < k → k ≤ q → ¬ (1 ≤ k ∧ ∀ w ∈ W, ¬ w ∣ k) :=
    ⟨Nat.findGreatest (fun k => 1 ≤ k ∧ ∀ w ∈ W, ¬ w ∣ k) q,
      Nat.findGreatest_spec (P := fun k => 1 ≤ k ∧ ∀ w ∈ W, ¬ w ∣ k) hq1
        ⟨le_refl 1, one_surv⟩,
      Nat.findGreatest_le _,
      fun k hk1 hk2 => Nat.findGreatest_is_greatest
        (P := fun k => 1 ≤ k ∧ ∀ w ∈ W, ¬ w ∣ k) hk1 hk2⟩
  -- write `a` as `a0 + 1`
  obtain ⟨a0, rfl⟩ : ∃ a0, a = a0 + 1 := ⟨a - 1, by omega⟩
  -- the old count is flat from `a0 + 1` to `q`, and jumps by one at `a0 + 1`
  have hq_eq : count_upto W q = count_upto W (a0 + 1) :=
    (count_upto_eq_of_gap W ha_le (fun k h1 h2 hk => hamax k h1 h2 ⟨by omega, hk⟩)).symm
  have hjump : count_upto W (a0 + 1) = count_upto W a0 + 1 := count_upto_succ_of_surv W a0 ha2
  -- the point `p * a0 + (p - 1)` (just before `p * (a0 + 1)`) divides by `p` to `a0`
  have hm_div : (p * a0 + (p - 1)) / p = a0 := by
    rw [Nat.add_comm (p * a0) (p - 1), Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmul : p * (a0 + 1) ≤ p * q := Nat.mul_le_mul_left p ha_le
  have hp1 := hp.one_le
  have hlt : p * a0 + (p - 1) < p * a0 + p := Nat.add_lt_add_left (Nat.sub_lt hpp one_pos) _
  -- that point is at most `n`; `r` is how far `n + 1` sits above `p * (a0 + 1)`
  have hm_le_n : p * a0 + (p - 1) ≤ n := by nlinarith
  have hle1 : p * (a0 + 1) ≤ n + 1 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = p * (a0 + 1) + r := Nat.exists_eq_add_of_le hle1
  have hrq : (p : ℚ) * ((a0 : ℚ) + 1) + r = n + 1 := by exact_mod_cast hr.symm
  -- the old discrepancy bounds used: at `n` (lower), at `a0 + 1` (upper), at the point (lower)
  have g1 := (hD n).2
  have g3 := (hD (a0 + 1)).1
  push_cast at g3
  have g4 := (hD (p * a0 + (p - 1))).2
  have hmcast : ((p * a0 + (p - 1) : ℕ) : ℚ) + 1 = (p : ℚ) * ((a0 : ℚ) + 1) := by
    push_cast [Nat.cast_sub hp1]
    ring
  rw [hmcast] at g4
  -- the new count only grows from the point to `n` (Meissel's identity at both ends)
  have g6 : count_upto (insert p W) (p * a0 + (p - 1)) ≤ count_upto (insert p W) n :=
    count_upto_mono _ hm_le_n
  rw [hM (p * a0 + (p - 1)), hM n, hm_div, hqd, hq_eq] at g6
  rw [hq_eq]
  -- **Routine.** The new discrepancy, rewritten through the old discrepancies at `n` and `a0 + 1`.
  have idA : count_upto W n - count_upto W (a0 + 1)
        - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p)
      = (count_upto W n - ((n : ℚ) + 1) * share W)
        - (count_upto W (a0 + 1) - ((a0 : ℚ) + 1) * share W)
        + (r : ℚ) * share W / p := by
    have en : (n : ℚ) + 1 = p * ((a0 : ℚ) + 1) + r := by linear_combination -hrq
    rw [en]
    field_simp
    ring
  -- **Routine.** The same at the point, through the old discrepancies there and at `a0`.
  have idB : count_upto W (p * a0 + (p - 1)) - count_upto W a0
        - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p)
      = (count_upto W (p * a0 + (p - 1)) - (p : ℚ) * ((a0 : ℚ) + 1) * share W)
        - ((count_upto W a0 + 1) - ((a0 : ℚ) + 1) * share W) + 1
        - (r : ℚ) * share W * ((p : ℚ) - 1) / p := by
    have en : (n : ℚ) + 1 = p * ((a0 : ℚ) + 1) + r := by linear_combination -hrq
    rw [en]
    field_simp
    ring
  rw [hjump] at g3
  -- Bound A
  have hA : -2 * D + (r : ℚ) * share W / p
      ≤ count_upto W n - count_upto W (a0 + 1)
        - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p) := by
    rw [idA, hjump]; linarith
  -- Bound B
  have hB : -2 * D + 1 - (r : ℚ) * share W * ((p : ℚ) - 1) / p
      ≤ count_upto W n - count_upto W (a0 + 1)
        - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p) := by
    have : count_upto W (p * a0 + (p - 1)) - count_upto W a0
          - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p)
        ≤ count_upto W n - count_upto W (a0 + 1)
          - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p) := by
      linarith
    rw [idB] at this
    linarith
  -- choose the bound by whether `r` times the share is at least 1
  by_cases hT : 1 ≤ (r : ℚ) * share W
  · -- Bound A wins
    have h7 : 0 ≤ ((r : ℚ) * share W - 1) / p := div_nonneg (by linarith) hppos.le
    have h8 : ((r : ℚ) * share W - 1) / p = (r : ℚ) * share W / p - 1 / p := sub_div _ _ _
    linarith
  · -- Bound B wins
    have h7 : 0 ≤ (1 - (r : ℚ) * share W) * ((p : ℚ) - 1) / p :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hppos.le
    have h8 : -2 * D + 1 - (r : ℚ) * share W * ((p : ℚ) - 1) / p
        = -(2 * D - 1 / p) + (1 - (r : ℚ) * share W) * ((p : ℚ) - 1) / p := by
      field_simp
      ring
    linarith

/-- **Step (lower side).** With `q = n / p` and the old discrepancy bound `D`, the new
discrepancy just before `n + 1` is at least `-(2 * D - 1 / p)`.

Roadmap: if `q = 0` the old bound at `n` gives it directly. Otherwise take the
last old survivor `a0 + 1` at or below `q` and let `r` be how far `n + 1` sits
above `p * (a0 + 1)`; Bounds A and B mirror the upper side. -/
private theorem lower_side (W : Finset ℕ) (p : ℕ) (D : ℚ) (hp : p.Prime)
    (hW : ∀ q ∈ W, q.Prime)
    (hD : ∀ n : ℕ, count_upto W n - (n : ℚ) * share W ≤ D ∧
      -D ≤ count_upto W n - ((n : ℚ) + 1) * share W)
    (hM : ∀ n : ℕ, count_upto (insert p W) n = count_upto W n - count_upto W (n / p))
    (n q j : ℕ) (hqd : n / p = q) (hdiv : p * q + j = n) (hmod : j < p) :
    -(2 * D - 1 / (p : ℚ))
      ≤ count_upto W n - count_upto W q - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p) := by
  classical
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hpp : 0 < p := hp.pos
  have hs0 := share_nonneg W
  -- 1 survives every wheel
  have one_surv : ∀ w ∈ W, ¬ w ∣ 0 + 1 := by
    intro w hw h
    exact (hW w hw).one_lt.ne' (Nat.dvd_one.mp h)
  -- the bound `D` is at least one half
  have hhalf : 1 ≤ 2 * D := two_D_ge_one W D hW hD
  have hpinv : 1 / (p : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  by_cases hq0 : q = 0
  · -- `n` below `p`: nothing is subtracted, and the old bound at `n` is enough
    rw [hq0, count_upto_zero]
    have g1 := (hD n).2
    have idq : count_upto W n - 0 - ((n : ℚ) + 1) * (share W * ((p : ℚ) - 1) / p)
        = (count_upto W n - ((n : ℚ) + 1) * share W) + ((n : ℚ) + 1) * share W / p := by
      field_simp
      ring
    have hnn : 0 ≤ ((n : ℚ) + 1) * share W / p :=
      div_nonneg (mul_nonneg (by positivity) hs0) hppos.le
    rw [idq]
    linarith
  · exact lower_side_pos W p D hp hW hD hM n q j hqd hdiv hmod (by omega)


/-- **Step.** The new share is the old share times `(p − 1) / p`: over one new cycle, Meissel's
identity subtracts one old cycle's count from `p` old cycles' count. -/
private theorem share_insert (hF : RNS.UniformSubdivision.frozen_wheels_repeat) (W : Finset ℕ)
    (p : ℕ) (hp : p.Prime) (hpW : p ∉ W)
    (hM : ∀ n : ℕ, count_upto (insert p W) n = count_upto W n - count_upto W (n / p)) :
    share (insert p W) = share W * ((p : ℚ) - 1) / p := by
  have hprod : (insert p W).prod id = p * W.prod id := Finset.prod_insert hpW
  -- over one new cycle, Meissel's identity subtracts the count over one old cycle
  have h1 : ((survivors_upto (insert p W) (p * W.prod id)).card : ℚ)
      = count_upto W (p * W.prod id) - count_upto W (W.prod id) := by
    have := hM (p * W.prod id)
    rw [Nat.mul_div_cancel_left _ hp.pos] at this
    exact this
  -- the old wheels repeat `p` times over the new cycle
  have h2 : count_upto W (p * W.prod id) = p * count_upto W (W.prod id) := by
    have := hF W p 0
    rw [Nat.add_zero] at this
    have hz := count_upto_zero W
    unfold count_upto at hz ⊢
    rw [this]
    push_cast
    rw [hz]
    ring
  unfold share
  rw [hprod, h1, h2]
  unfold count_upto
  push_cast
  field_simp

/-- The claim `discrepancy_bound_insert`: **adding one wheel at most doubles the
largest discrepancy, minus one over the new prime**, as a step from
`UniformSubdivision.frozen_wheels_repeat` and
`BuchstabIdentity.legendre_phi_recurrence` (Meissel's identity).

Roadmap: Meissel's identity writes the new count through the old one; frozen
wheels give the new share (the old share times (p − 1)/p); then the upper and
lower sides above finish the two halves of the bound. -/
theorem discrepancy_bound_insert_step
    (hF : RNS.UniformSubdivision.frozen_wheels_repeat)
    (hL : RNS.BuchstabIdentity.legendre_phi_recurrence) : discrepancy_bound_insert := by
  intro W p D hp hW hpW hD0
  classical
  -- the old bound, in terms of `count_upto`
  have hD : ∀ n : ℕ, count_upto W n - (n : ℚ) * share W ≤ D ∧
      -D ≤ count_upto W n - ((n : ℚ) + 1) * share W := by
    unfold discrepancy_bound at hD0
    simpa only [count_upto_def] using hD0
  have hPpos : 0 < W.prod id := Finset.prod_pos (fun q hq => (hW q hq).pos)
  -- Meissel's identity, as rational numbers
  have hM : ∀ n : ℕ, count_upto (insert p W) n = count_upto W n - count_upto W (n / p) := by
    intro n
    unfold count_upto
    have hO := hL W p n hW hp hpW
    rw [show (survivors_upto (insert p W) n).card
        = (survivors_upto W n).card - (survivors_upto W (n / p)).card by omega,
      Nat.cast_sub (Finset.card_le_card (survivors_upto_mono W (Nat.div_le_self n p)))]
  -- the new share: the old share times (p − 1)/p
  have hshare := share_insert hF W p hp hpW hM
  -- above any point there is an old survivor (one more than a multiple of the cycle)
  have hex : ∀ q : ℕ, ∃ b, q + 1 ≤ b ∧ ∀ w ∈ W, ¬ w ∣ b := by
    intro q
    refine ⟨W.prod id * (q + 1) + 1, Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ hPpos), ?_⟩
    intro w hw hdvd
    have hwP : w ∣ W.prod id * (q + 1) :=
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hw) (q + 1)
    have h1 : w ∣ 1 := (Nat.dvd_add_right hwP).mp hdvd
    exact (hW w hw).one_lt.ne' (Nat.dvd_one.mp h1)
  -- now check the bound at every whole number `n`
  unfold discrepancy_bound
  intro n
  rw [count_upto_def, hM n, hshare]
  -- write `n = p * q + j` with `j < p`
  exact ⟨upper_side W p D hp hD hM hex n (n / p) (n % p) rfl (Nat.div_add_mod n p)
      (Nat.mod_lt n hp.pos),
    lower_side W p D hp hW hD hM n (n / p) (n % p) rfl (Nat.div_add_mod n p)
      (Nat.mod_lt n hp.pos)⟩

end RNS.DiscrepancyBound

#print axioms RNS.DiscrepancyBound.discrepancy_bound_insert_step
