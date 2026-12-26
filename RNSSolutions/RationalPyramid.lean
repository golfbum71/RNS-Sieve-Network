/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import RNSNetwork.Nodes.RationalPyramid.Conclusions

/-!
# Proofs for RationalPyramid

Imports claims only; this node rests on no other node.

The rooms, pairs and pyramid claims are short case checks. The trails turn on
one invariant (`Straddles`): the number always lies strictly between its two
neighbors, whose cross products differ by exactly 1. Once the right neighbor is
no longer 1/0, that puts the number within one part in the bottom of the
fraction being stood on, and the bottoms grow without end (`bottom_grows`).
-/

namespace RNS.RationalPyramid

/-! ## Rooms -/

/-- The claim `two_per_room`. -/
theorem two_per_room_holds : two_per_room := by
  constructor
  -- Every guest is a column number from 5 up.
  · intro room
    unfold column_guest col_minus col_plus
    split_ifs <;> omega
  -- Every column number has a room, read off from its turn count, and only one.
  · intro m hm hcol
    rcases hcol with h | h
    -- The 6n - 1 column goes to the even rooms.
    · refine ⟨2 * (m / 6), ?_, ?_⟩
      · change column_guest (2 * (m / 6)) = m
        unfold column_guest col_minus col_plus
        split_ifs <;> omega
      · intro room hroom
        unfold column_guest col_minus col_plus at hroom
        split_ifs at hroom <;> omega
    -- The 6n + 1 column goes to the odd rooms.
    · refine ⟨2 * (m / 6 - 1) + 1, ?_, ?_⟩
      · change column_guest (2 * (m / 6 - 1) + 1) = m
        unfold column_guest col_minus col_plus
        split_ifs <;> omega
      · intro room hroom
        unfold column_guest col_minus col_plus at hroom
        split_ifs at hroom <;> omega

/-! ## Pairs -/

/-- **Routine.** The partner of 0 is the half. -/
private theorem partner_zero (start : ℝ) : partner start 0 = start / 2 := by
  unfold partner
  rw [if_pos rfl]

/-- **Routine.** The partner of the half is 0. -/
private theorem partner_half {start : ℝ} (h : 0 < start) : partner start (start / 2) = 0 := by
  unfold partner
  rw [if_neg (half_pos h).ne', if_pos rfl]

/-- **Routine.** Any other number's partner is what is missing from the start. -/
private theorem partner_other {start x : ℝ} (h0 : x ≠ 0) (h1 : x ≠ start / 2) :
    partner start x = start - x := by
  unfold partner
  rw [if_neg h0, if_neg h1]

/-- The claim `pairs_fill`. -/
theorem pairs_fill_holds : pairs_fill := by
  intro start hs x hx
  obtain ⟨hx0, hxs⟩ := hx
  -- Three cases: the number is 0, the half, or anything else.
  by_cases h0 : x = 0
  · subst h0
    rw [partner_zero, partner_half hs]
    exact ⟨⟨by linarith, by linarith⟩, (half_pos hs).ne', rfl, fun h => absurd rfl h⟩
  by_cases h1 : x = start / 2
  · subst h1
    rw [partner_half hs, partner_zero]
    exact ⟨⟨le_refl _, hs⟩, (half_pos hs).ne, rfl, fun _ h => absurd rfl h⟩
  -- Otherwise what is missing from the start is again neither 0 nor the half.
  have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
  have h0' : start - x ≠ 0 := by
    intro h
    linarith
  have h1' : start - x ≠ start / 2 := fun h => h1 (by linarith)
  rw [partner_other h0 h1, partner_other h0' h1']
  exact ⟨⟨by linarith, by linarith⟩, fun h => h1 (by linarith), by ring, fun _ _ => by ring⟩

open Classical in
/-- The start read back from the two numbers in a room: twice the other one if
one of them is 0, and otherwise their sum. -/
private noncomputable def start_of (a b : ℝ) : ℝ :=
  if a = 0 then 2 * b else if b = 0 then 2 * a else a + b

/-- **Routine.** The order of the two numbers does not matter. -/
private theorem start_of_comm (a b : ℝ) : start_of a b = start_of b a := by
  unfold start_of
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, add_comm]

/-- **Key.** The two numbers in a room give back its start. -/
private theorem start_of_partner {start x : ℝ} (hs : 0 < start) (hx : x ∈ Set.Ico 0 start) :
    start_of x (partner start x) = start := by
  obtain ⟨-, hxs⟩ := hx
  unfold start_of
  -- The room of 0 and the half gives twice the half.
  by_cases h0 : x = 0
  · subst h0
    rw [if_pos rfl, partner_zero]
    ring
  by_cases h1 : x = start / 2
  · subst h1
    rw [if_neg h0, partner_half hs, if_pos rfl]
    ring
  -- Any other room gives the sum, which is the start.
  have h2 : start - x ≠ 0 := by
    intro h
    linarith
  rw [if_neg h0, partner_other h0 h1, if_neg h2]
  ring

/-- The claim `room_has_one_start`. -/
theorem room_has_one_start_holds : room_has_one_start := by
  intro r s hr hs x hx y hy hroom
  -- Read each start back from its room; the rooms are equal, in one order or the other.
  have h1 := start_of_partner hr hx
  have h2 := start_of_partner hs hy
  rcases Set.pair_eq_pair_iff.mp hroom with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [hb, ha] at h1
    exact h1.symm.trans h2
  · rw [hb, ha, start_of_comm] at h1
    exact h1.symm.trans h2

/-! ## The pyramid -/

/-- The claim `start_and_multiple`. -/
theorem start_and_multiple_holds : start_and_multiple := by
  intro a b ha hb
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  -- The multiple is the largest shared factor, and the start is what is left.
  refine ⟨(a / Nat.gcd a b, b / Nat.gcd a b, Nat.gcd a b),
    ⟨hg, Nat.coprime_div_gcd_div_gcd hg, (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm⟩, ?_⟩
  -- Any other start and multiple has the same shared factor, so it is the same one.
  rintro ⟨c, d, k⟩ ⟨hk, hcop, h1, h2⟩
  dsimp only at hk hcop h1 h2
  have hgk : Nat.gcd a b = k := by
    rw [h1, h2, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hcop, Nat.mul_one]
  have hc : a / k = c := by rw [h1, Nat.mul_div_cancel_left c hk]
  have hd : b / k = d := by rw [h2, Nat.mul_div_cancel_left d hk]
  rw [hgk, hc, hd]

/-- The claim `endless_skips`. -/
theorem endless_skips_holds : endless_skips := by
  intro a b ha hb
  constructor
  -- Different multiples sit on different spots, so the line never ends.
  · apply Set.infinite_of_injective_forall_mem (f := fun k : Nat => ((k + 1) * a, (k + 1) * b))
    · intro i j h
      have h1 : (i + 1) * a = (j + 1) * a := congrArg Prod.fst h
      have h2 : i + 1 = j + 1 := Nat.eq_of_mul_eq_mul_right ha h1
      omega
    · intro k
      exact ⟨k + 1, Nat.succ_pos k, rfl⟩
  -- Every spot on the line has the value of the fraction it started from.
  · ext q
    constructor
    · rintro ⟨s, ⟨k, hk, rfl⟩, rfl⟩
      have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      change ((k * a : Nat) : ℚ) / ((k * b : Nat) : ℚ) = (a : ℚ) / (b : ℚ)
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hk']
    · intro hq
      refine ⟨(1 * a, 1 * b), ⟨1, Nat.one_pos, rfl⟩, ?_⟩
      rw [Nat.one_mul, Nat.one_mul]
      exact hq

/-- The claim `pyramid_listed`. -/
theorem pyramid_listed_holds : pyramid_listed := by
  constructor
  -- Mathlib's pairing of whole numbers with pairs is one such path.
  · exact ⟨Nat.unpair, fun a b => ⟨Nat.pair a b, Nat.unpair_pair a b⟩⟩
  -- If a list caught every real between 0 and 1, those reals would be listable.
  · intro rooms
    have hunc : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real zero_lt_one, not_le]
      exact Cardinal.aleph0_lt_continuum
    by_contra h
    apply hunc
    refine (Set.countable_range rooms).mono ?_
    intro x hx
    by_contra hx'
    exact h ⟨x, hx, fun n hn => hx' ⟨n, hn⟩⟩

/-! ## The trails -/

/-- The number lies strictly between its two neighbors, and the neighbors'
cross products differ by exactly 1. -/
private structure Straddles (x : ℝ) (s : Neighbors) : Prop where
  below : (s.left_top : ℝ) < x * (s.left_bottom : ℝ)
  above : x * (s.right_bottom : ℝ) < (s.right_top : ℝ)
  unit : s.right_top * s.left_bottom = s.left_top * s.right_bottom + 1

/-- **Routine.** The left neighbor's bottom is never 0. -/
private theorem left_bottom_pos {x : ℝ} {s : Neighbors} (h : Straddles x s) :
    0 < s.left_bottom := by
  by_contra hc
  have h0 : s.left_bottom = 0 := by omega
  have hb := h.below
  rw [h0, Nat.cast_zero, mul_zero] at hb
  exact absurd hb (not_lt.mpr (Nat.cast_nonneg _))

/-- **Step.** An irrational number is never equal to the fraction being stood on. -/
private theorem never_lands {x : ℝ} (hx : Irrational x) {s : Neighbors}
    (hb : 0 < s.standing_bottom) :
    (s.standing_top : ℝ) ≠ x * (s.standing_bottom : ℝ) := by
  intro he
  apply hx
  have hb' : (s.standing_bottom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  -- Otherwise the number would be that fraction.
  refine ⟨(s.standing_top : ℚ) / (s.standing_bottom : ℚ), ?_⟩
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_eq_iff hb']
  exact he

/-- **Key.** The walk toward a positive irrational always straddles it. -/
private theorem straddles_walk {x : ℝ} (h0 : 0 < x) (hx : Irrational x) :
    ∀ n : Nat, Straddles x (walk x n)
  | 0 => ⟨by simpa [walk] using h0, by simp [walk], by simp [walk]⟩
  | n + 1 => by
    have ih := straddles_walk h0 hx n
    have hunit := ih.unit
    change Straddles x ((walk x n).take_turn (turns_left x n))
    by_cases h : turns_left x n
    -- Going left, the fraction stood on becomes the right neighbor.
    · rw [Neighbors.take_turn, if_pos h]
      refine ⟨ih.below, h, ?_⟩
      dsimp only [Neighbors.standing_top, Neighbors.standing_bottom]
      rw [Nat.add_mul, Nat.mul_add]
      omega
    -- Going right, it becomes the left neighbor, and it is never the number itself.
    · have hbot : 0 < (walk x n).standing_bottom := Nat.add_pos_left (left_bottom_pos ih) _
      rw [Neighbors.take_turn, if_neg h]
      refine ⟨lt_of_le_of_ne (not_lt.mp h) (never_lands hx hbot), ih.above, ?_⟩
      dsimp only [Neighbors.standing_top, Neighbors.standing_bottom]
      rw [Nat.add_mul, Nat.mul_add]
      omega

/-- **Step.** While the right neighbor is still 1/0, the left neighbor just
counts the steps. -/
private theorem count_up {x : ℝ} (h0 : 0 < x) (hx : Irrational x) :
    ∀ n : Nat, (walk x n).right_bottom = 0 →
      (walk x n).left_top = n ∧ (walk x n).left_bottom = 1
  | 0 => fun _ => ⟨rfl, rfl⟩
  | n + 1 => by
    have ih := count_up h0 hx n
    have hs := straddles_walk h0 hx n
    have hpos := left_bottom_pos hs
    change ((walk x n).take_turn (turns_left x n)).right_bottom = 0 →
      ((walk x n).take_turn (turns_left x n)).left_top = n + 1 ∧
      ((walk x n).take_turn (turns_left x n)).left_bottom = 1
    by_cases h : turns_left x n
    -- A left turn gives the right neighbor a real bottom.
    · rw [Neighbors.take_turn, if_pos h]
      dsimp only [Neighbors.standing_top, Neighbors.standing_bottom]
      intro hz
      omega
    -- A right turn adds 1 to the left neighbor's top.
    · rw [Neighbors.take_turn, if_neg h]
      dsimp only [Neighbors.standing_top, Neighbors.standing_bottom]
      intro hz
      obtain ⟨h1, h2⟩ := ih hz
      have hu := hs.unit
      rw [hz, h2, Nat.mul_one, Nat.mul_zero] at hu
      omega

/-- **Step.** Once the steps have passed the number, the right neighbor has a
real bottom. -/
private theorem right_bottom_pos {x : ℝ} (h0 : 0 < x) (hx : Irrational x) {n : Nat}
    (hn : x ≤ (n : ℝ)) : 0 < (walk x n).right_bottom := by
  by_contra hc
  obtain ⟨h1, h2⟩ := count_up h0 hx n (by omega)
  -- Otherwise the left neighbor would be n/1, which is not below the number.
  have hb := (straddles_walk h0 hx n).below
  rw [h1, h2, Nat.cast_one, mul_one] at hb
  linarith

/-- **Key.** From then on the bottoms grow by at least 1 at every step. -/
private theorem bottom_grows {x : ℝ} (h0 : 0 < x) (hx : Irrational x) :
    ∀ k : Nat, k + 2 ≤ (walk x (⌈x⌉₊ + k)).standing_bottom
  | 0 => by
    have h1 := left_bottom_pos (straddles_walk h0 hx (⌈x⌉₊ + 0))
    have h2 := right_bottom_pos h0 hx (n := ⌈x⌉₊ + 0) (Nat.le_ceil x)
    unfold Neighbors.standing_bottom
    omega
  | k + 1 => by
    have ih := bottom_grows h0 hx k
    have h1 := left_bottom_pos (straddles_walk h0 hx (⌈x⌉₊ + k))
    have hle : x ≤ ((⌈x⌉₊ + k : Nat) : ℝ) :=
      le_trans (Nat.le_ceil x) (Nat.cast_le.mpr (Nat.le_add_right _ k))
    have h2 := right_bottom_pos h0 hx hle
    change k + 1 + 2 ≤
      ((walk x (⌈x⌉₊ + k)).take_turn (turns_left x (⌈x⌉₊ + k))).standing_bottom
    unfold Neighbors.standing_bottom at ih
    -- Either turn adds one of the two neighbors' bottoms, each at least 1.
    by_cases h : turns_left x (⌈x⌉₊ + k)
    · rw [Neighbors.take_turn, if_pos h]
      dsimp only [Neighbors.standing_bottom]
      omega
    · rw [Neighbors.take_turn, if_neg h]
      dsimp only [Neighbors.standing_bottom]
      omega

/-- **Key.** Once the right neighbor has a real bottom, the number is within one
part in the bottom of the fraction being stood on. -/
private theorem trail_close {x : ℝ} {s : Neighbors} (h : Straddles x s)
    (hr : 0 < s.right_bottom) :
    |x - (s.standing_top : ℝ) / (s.standing_bottom : ℝ)| < 1 / (s.standing_bottom : ℝ) := by
  have hl : (1 : ℝ) ≤ s.left_bottom := by exact_mod_cast left_bottom_pos h
  have hr' : (1 : ℝ) ≤ s.right_bottom := by exact_mod_cast hr
  have hu : (s.right_top : ℝ) * s.left_bottom = s.left_top * s.right_bottom + 1 := by
    exact_mod_cast h.unit
  -- The gaps to the two neighbors, multiplied out by the bottoms, are positive
  have hgl : 0 < x * (s.left_bottom : ℝ) - s.left_top := sub_pos.mpr h.below
  have hgr : 0 < (s.right_top : ℝ) - x * s.right_bottom := sub_pos.mpr h.above
  have hB : (0 : ℝ) < (s.standing_bottom : ℝ) := by
    unfold Neighbors.standing_bottom
    push_cast
    linarith
  have heq : x - (s.standing_top : ℝ) / (s.standing_bottom : ℝ) =
      (x * (s.standing_bottom : ℝ) - s.standing_top) / (s.standing_bottom : ℝ) := by
    rw [sub_div, mul_div_cancel_right₀ _ hB.ne']
  rw [heq, abs_div, abs_of_pos hB, div_lt_div_iff_of_pos_right hB]
  unfold Neighbors.standing_top Neighbors.standing_bottom
  push_cast
  -- and each is below 1, because weighted by the bottoms they add to exactly 1.
  have hl1 : x * (s.left_bottom : ℝ) - s.left_top < 1 := by
    nlinarith [mul_pos hgr (lt_of_lt_of_le one_pos hl), mul_nonneg hgl.le (sub_nonneg.mpr hr')]
  have hr1 : (s.right_top : ℝ) - x * s.right_bottom < 1 := by
    nlinarith [mul_pos hgl (lt_of_lt_of_le one_pos hr'), mul_nonneg hgr.le (sub_nonneg.mpr hl)]
  rw [abs_lt]
  constructor <;> linarith

/-- The claim `trail_closes_in`. -/
theorem trail_closes_in_holds : trail_closes_in := by
  intro x h0 hx ε hε
  -- Go far enough that one part in the bottom is smaller than the distance asked for.
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨⌈x⌉₊ + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = ⌈x⌉₊ + k := ⟨n - ⌈x⌉₊, by omega⟩
  have hle : x ≤ ((⌈x⌉₊ + k : Nat) : ℝ) :=
    le_trans (Nat.le_ceil x) (Nat.cast_le.mpr (Nat.le_add_right _ k))
  have hclose := trail_close (straddles_walk h0 hx _) (right_bottom_pos h0 hx hle)
  have hgrow : K + 1 ≤ (walk x (⌈x⌉₊ + k)).standing_bottom := by
    have := bottom_grows h0 hx k
    omega
  have hgrow' : (K : ℝ) + 1 ≤ ((walk x (⌈x⌉₊ + k)).standing_bottom : ℝ) := by exact_mod_cast hgrow
  have hpart := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < K + 1) hgrow'
  unfold trail
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  linarith

/-- **Step.** The same turns give the same walk. -/
private theorem same_walk {x y : ℝ} (h : ∀ n : Nat, turns_left x n ↔ turns_left y n) :
    ∀ n : Nat, walk x n = walk y n
  | 0 => rfl
  | n + 1 => congrArg₂ Neighbors.take_turn (same_walk h n) (propext (h n))

/-- The claim `trail_is_unique`. -/
theorem trail_is_unique_holds : trail_is_unique := by
  intro x y hx0 hx hy0 hy hturns
  by_contra hne
  -- If the numbers differed, take half the distance between them.
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := trail_closes_in_holds x hx0 hx (|x - y| / 2) (half_pos hd)
  obtain ⟨M, hM⟩ := trail_closes_in_holds y hy0 hy (|x - y| / 2) (half_pos hd)
  -- Far enough along, the one shared trail is closer than that to both,
  have h1 := hN (N + M) (Nat.le_add_right N M)
  have h2 := hM (N + M) (Nat.le_add_left M N)
  have hsame : trail x (N + M) = trail y (N + M) := by
    unfold trail
    rw [same_walk hturns]
  rw [hsame] at h1
  rw [abs_sub_comm] at h2
  -- which is impossible.
  have h3 := abs_sub_le x (trail y (N + M) : ℝ) y
  linarith

end RNS.RationalPyramid

#print axioms RNS.RationalPyramid.two_per_room_holds
#print axioms RNS.RationalPyramid.pairs_fill_holds
#print axioms RNS.RationalPyramid.room_has_one_start_holds
#print axioms RNS.RationalPyramid.start_and_multiple_holds
#print axioms RNS.RationalPyramid.endless_skips_holds
#print axioms RNS.RationalPyramid.pyramid_listed_holds
#print axioms RNS.RationalPyramid.trail_closes_in_holds
#print axioms RNS.RationalPyramid.trail_is_unique_holds
