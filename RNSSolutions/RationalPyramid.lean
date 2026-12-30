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

Imports claims only; this node rests on no other node. The sizes of a stretch and of the line
come from Mathlib (`Cardinal.mk_Ioo_real`, `Cardinal.mk_real`).

The pairs and pyramid claims are short case checks. The trails turn on
one invariant (`Straddles`): the number is at or above its left neighbor and
strictly below its right one, and the neighbors' cross products differ by
exactly 1. Once the right neighbor is no longer 1/0, that puts the number
within one part in the bottom of the fraction being stood on, and the bottoms
grow without end (`bottom_grows`). A rational number may land on its left
neighbor; the walk then closes in on it from above.
-/

namespace RNS.RationalPyramid

/-! ## Pairs -/

/-- **Routine.** Membership in a stretch: between the ends and not the left-out end. -/
private theorem mem_stretch {a b x : ℝ} : x ∈ stretch a b ↔ x ∈ Set.uIcc a b ∧ x ≠ b := by
  unfold stretch
  rw [Set.mem_diff, Set.mem_singleton_iff]

/-- **Routine.** A stretch with a number on it has two different ends. -/
private theorem ne_of_mem_stretch {a b x : ℝ} (hx : x ∈ stretch a b) : a ≠ b := by
  intro hab
  rw [hab, mem_stretch, Set.uIcc_self, Set.mem_singleton_iff] at hx
  exact hx.2 hx.1

/-- **Routine.** The partner of the kept end is the middle. -/
private theorem partner_kept (a b : ℝ) : partner a b a = (a + b) / 2 := by
  unfold partner
  rw [if_pos rfl]

/-- **Routine.** The middle is not the kept end. -/
private theorem middle_ne_kept {a b : ℝ} (h : a ≠ b) : (a + b) / 2 ≠ a :=
  fun hm => h (by linarith)

/-- **Routine.** The partner of the middle is the kept end. -/
private theorem partner_middle {a b : ℝ} (h : a ≠ b) : partner a b ((a + b) / 2) = a := by
  unfold partner
  rw [if_neg (middle_ne_kept h), if_pos rfl]

/-- **Routine.** Any other number's partner is its mirror image. -/
private theorem partner_mirror {a b x : ℝ} (h0 : x ≠ a) (h1 : x ≠ (a + b) / 2) :
    partner a b x = a + b - x := by
  unfold partner
  rw [if_neg h0, if_neg h1]

/-- **Routine.** The middle is on the stretch. -/
private theorem middle_mem {a b : ℝ} (h : a ≠ b) : (a + b) / 2 ∈ stretch a b := by
  refine mem_stretch.mpr ⟨Set.mem_uIcc.mpr ?_, fun hm => h ?_⟩
  -- It lies between the ends, whichever end is the larger,
  · rcases le_total a b with hab | hab
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  -- and it is not the left-out end.
  · linarith

/-- **Step.** The mirror image of a number on the stretch, other than the kept
end, is on the stretch. -/
private theorem mirror_mem {a b x : ℝ} (hx : x ∈ stretch a b) (h0 : x ≠ a) :
    a + b - x ∈ stretch a b := by
  refine mem_stretch.mpr ⟨Set.mem_uIcc.mpr ?_, fun hm => h0 ?_⟩
  -- Mirroring swaps the distances to the two ends,
  · rcases Set.mem_uIcc.mp (mem_stretch.mp hx).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  -- and only the kept end mirrors to the left-out end.
  · linarith

/-- The claim `pairs_fill`. -/
theorem pairs_fill_holds : pairs_fill := by
  intro a b x hx
  have hab := ne_of_mem_stretch hx
  -- Three cases: the number is the kept end, the middle, or anything else.
  by_cases h0 : x = a
  · rw [h0, partner_kept, partner_middle hab]
    exact ⟨middle_mem hab, middle_ne_kept hab, rfl, fun h => absurd rfl h⟩
  by_cases h1 : x = (a + b) / 2
  · rw [h1, partner_middle hab, partner_kept]
    exact ⟨mem_stretch.mpr ⟨Set.left_mem_uIcc, hab⟩, (middle_ne_kept hab).symm, rfl,
      fun _ h => absurd rfl h⟩
  -- Otherwise the mirror image is again neither the kept end nor the middle.
  have hxb : x ≠ b := (mem_stretch.mp hx).2
  have h0' : a + b - x ≠ a := fun h => hxb (by linarith)
  have h1' : a + b - x ≠ (a + b) / 2 := fun h => h1 (by linarith)
  rw [partner_mirror h0 h1, partner_mirror h0' h1']
  exact ⟨mirror_mem hx h0, fun h => h1 (by linarith), by ring, fun _ _ => by ring⟩

open Classical in
/-- The start read back from the two numbers in a room, for a kept end `a`: twice the other one,
less `a`, if one of them is `a`, and otherwise their sum less `a`. -/
private noncomputable def start_of (a u v : ℝ) : ℝ :=
  if u = a then 2 * v - a else if v = a then 2 * u - a else u + v - a

/-- **Routine.** The order of the two numbers does not matter. -/
private theorem start_of_comm (a u v : ℝ) : start_of a u v = start_of a v u := by
  unfold start_of
  by_cases hu : u = a <;> by_cases hv : v = a <;> simp [hu, hv, add_comm]

/-- **Key.** The two numbers in a room give back its start. -/
private theorem start_of_partner {a start x : ℝ} (hs : start ≠ a) (hx : x ∈ stretch a start) :
    start_of a x (partner a start x) = start := by
  have hxs : x ≠ start := (mem_stretch.mp hx).2
  unfold start_of
  -- The room of the kept end and the middle gives twice the middle, less the kept end.
  by_cases h0 : x = a
  · rw [if_pos h0, h0, partner_kept]
    ring
  by_cases h1 : x = (a + start) / 2
  · rw [if_neg h0, h1, partner_middle hs.symm, if_pos rfl]
    ring
  -- Any other room gives the sum less the kept end, which is the start.
  have h2 : a + start - x ≠ a := fun h => hxs (by linarith)
  rw [if_neg h0, partner_mirror h0 h1, if_neg h2]
  ring

/-- The claim `room_has_one_start`. -/
theorem room_has_one_start_holds : room_has_one_start := by
  intro a r s x hx y hy hroom
  have hr := (ne_of_mem_stretch hx).symm
  have hs := (ne_of_mem_stretch hy).symm
  -- Read each start back from its room; the rooms are equal, in one order or the other.
  have h1 := start_of_partner hr hx
  have h2 := start_of_partner hs hy
  rcases Set.pair_eq_pair_iff.mp hroom with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [hb, ha] at h1
    exact h1.symm.trans h2
  · rw [hb, ha, start_of_comm] at h1
    exact h1.symm.trans h2

/-- The claim `pair_has_one_middle`. -/
theorem pair_has_one_middle_holds : pair_has_one_middle := by
  intro a b c d x y hxa hxm hyc hym hroom
  -- A mirror pair adds to the sum of the ends, whichever number comes first.
  rw [partner_mirror hxa hxm, partner_mirror hyc hym] at hroom
  rcases Set.pair_eq_pair_iff.mp hroom with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

/-! ## Stretches and the whole line -/

/-- **Step.** Sliding to `c` and stretching by a positive factor `r` with `(b - a) r = d - c`
matches the open stretch from `a` to `b` with the open stretch from `c` to `d`. -/
private theorem slide_stretch_bijOn {a b c d r : ℝ} (hr : 0 < r) (h : (b - a) * r = d - c) :
    Set.BijOn (fun x => c + (x - a) * r) (Set.Ioo a b) (Set.Ioo c d) := by
  refine ⟨fun x hx => ?_, fun x _ y _ hxy => ?_, fun y hy => ?_⟩
  -- Each number lands inside the second stretch,
  · simp only [Set.mem_Ioo] at hx ⊢
    have h1 : 0 < (x - a) * r := mul_pos (sub_pos.mpr hx.1) hr
    have h2 : (x - a) * r < (b - a) * r := mul_lt_mul_of_pos_right (by linarith [hx.2]) hr
    constructor <;> linarith
  -- different numbers land on different numbers,
  · have hxy' : c + (x - a) * r = c + (y - a) * r := hxy
    have h := mul_right_cancel₀ hr.ne' (add_left_cancel hxy')
    linarith
  -- and every number of the second stretch is reached, from c + (y - c) / r.
  · rw [Set.mem_Ioo] at hy
    have h1 : 0 < (y - c) / r := div_pos (sub_pos.mpr hy.1) hr
    have h2 : (y - c) / r < b - a := (div_lt_iff₀ hr).mpr (by linarith [hy.2])
    refine ⟨a + (y - c) / r, Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩, ?_⟩
    have h3 : (a + (y - c) / r - a) * r = y - c := by
      rw [show a + (y - c) / r - a = (y - c) / r by ring, div_mul_cancel₀ _ hr.ne']
    show c + (a + (y - c) / r - a) * r = y
    linarith

/-- The claim `stretches_match`. -/
theorem stretches_match_holds : stretches_match := by
  intro a b c d hab hcd
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  exact slide_stretch_bijOn (div_pos (sub_pos.mpr hcd) (sub_pos.mpr hab))
    (by rw [mul_div_assoc', mul_div_cancel_left₀ _ hba])

/-- The claim `line_in_copies`: Mathlib's `existsUnique_sub_zsmul_mem_Ico`, read as copies. -/
theorem line_in_copies_holds : line_in_copies := by
  intro a L hL x
  -- x lies in copy k exactly when x - k L lies in the first copy.
  refine (existsUnique_congr fun k => ?_).mp (existsUnique_sub_zsmul_mem_Ico hL x a)
  simp only [Set.mem_Ico, zsmul_eq_mul, add_mul, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The claim `stretch_matches_line`: a stretch and the line both have the size of the reals
(Mathlib `Cardinal.mk_Ioo_real`, `Cardinal.mk_real`). -/
theorem stretch_matches_line_holds : stretch_matches_line := by
  intro a b hab
  exact Cardinal.eq.mp (by rw [Cardinal.mk_Ioo_real hab, Cardinal.mk_real])

/-! ## The pyramid -/

/-- The claim `start_and_multiple`. -/
theorem start_and_multiple_holds : start_and_multiple := by
  intro a b hab
  -- The largest shared factor is positive, as top and bottom are not both 0.
  have hg : 0 < Nat.gcd a b := by
    rcases hab with h | h
    · exact Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero h)
    · exact Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero h)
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

/-- The claim `endless_skips_one_value`. -/
theorem endless_skips_one_value_holds : endless_skips_one_value := by
  intro a b hb
  constructor
  -- Different multiples sit on different spots, so the line never ends.
  · apply Set.infinite_of_injective_forall_mem (f := fun k : Nat => ((k + 1) * a, (k + 1) * b))
    · intro i j h
      have h1 : (i + 1) * b = (j + 1) * b := congrArg Prod.snd h
      have h2 : i + 1 = j + 1 := Nat.eq_of_mul_eq_mul_right hb h1
      omega
    · intro k
      exact ⟨k + 1, Nat.succ_pos k, rfl⟩
  -- Every spot on the line has the value of the fraction it started from.
  · ext q
    constructor
    · rintro ⟨s, ⟨k, hk, rfl⟩, rfl⟩
      have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      rw [Set.mem_singleton_iff]
      dsimp only
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hk']
    · intro hq
      rw [Set.mem_singleton_iff] at hq
      exact ⟨(a, b), ⟨1, Nat.one_pos, by rw [Nat.one_mul, Nat.one_mul]⟩, hq⟩

/-- The claim `pyramid_listed`. -/
theorem pyramid_listed_holds : pyramid_listed := by
  constructor
  -- Mathlib's pairing of whole numbers with pairs is one such path.
  · exact ⟨Nat.unpair, fun a b => ⟨Nat.pair a b, Nat.unpair_pair a b⟩⟩
  -- If a list caught every real between 0 and 1, those reals would be listable.
  · intro rooms
    have hunc : ¬ (Set.Ioo (0 : ℝ) 1).Countable :=
      fun h => not_lt.mpr (Cardinal.Real.Ioo_countable_iff.mp h) zero_lt_one
    by_contra h
    apply hunc
    refine (Set.countable_range rooms).mono ?_
    intro x hx
    by_contra hx'
    exact h ⟨x, hx, fun n hn => hx' ⟨n, hn⟩⟩

/-! ## The trails -/

/-- The number is at or above its left neighbor and strictly below its right
one, and the neighbors' cross products differ by exactly 1. -/
private structure Straddles (x : ℝ) (s : Neighbors) : Prop where
  below : (s.left_top : ℝ) ≤ x * (s.left_bottom : ℝ)
  above : x * (s.right_bottom : ℝ) < (s.right_top : ℝ)
  unit : s.right_top * s.left_bottom = s.left_top * s.right_bottom + 1

/-- **Routine.** One step of the walk is a turn, left or right as the number says. -/
private theorem walk_succ (x : ℝ) (n : Nat) :
    walk x (n + 1) = (walk x n).take_turn (turns_left x n) := rfl

/-- **Routine.** Going left, the fraction stood on becomes the right neighbor. -/
private theorem take_turn_of_pos {s : Neighbors} {p : Prop} (h : p) :
    s.take_turn p = ⟨s.left_top, s.left_bottom, s.left_top + s.right_top,
      s.left_bottom + s.right_bottom⟩ := by
  rw [Neighbors.take_turn, if_pos h]
  rfl

/-- **Routine.** Going right, the fraction stood on becomes the left neighbor. -/
private theorem take_turn_of_neg {s : Neighbors} {p : Prop} (h : ¬ p) :
    s.take_turn p = ⟨s.left_top + s.right_top, s.left_bottom + s.right_bottom, s.right_top,
      s.right_bottom⟩ := by
  rw [Neighbors.take_turn, if_neg h]
  rfl

/-- **Routine.** The left neighbor's bottom is never 0: the cross products differ by 1. -/
private theorem left_bottom_pos {x : ℝ} {s : Neighbors} (h : Straddles x s) :
    0 < s.left_bottom := by
  by_contra hc
  have hu := h.unit
  rw [show s.left_bottom = 0 by omega, Nat.mul_zero] at hu
  omega

/-- **Key.** The walk toward a number at least 0 always straddles it. -/
private theorem straddles_walk {x : ℝ} (h0 : 0 ≤ x) :
    ∀ n : Nat, Straddles x (walk x n)
  | 0 => ⟨by simpa [walk] using h0, by simp [walk], by simp [walk]⟩
  | n + 1 => by
    have ih := straddles_walk h0 n
    have hunit := ih.unit
    rw [walk_succ]
    unfold turns_left Neighbors.standing_top Neighbors.standing_bottom
    by_cases h : x * (((walk x n).left_bottom + (walk x n).right_bottom : Nat) : ℝ) <
        (((walk x n).left_top + (walk x n).right_top : Nat) : ℝ)
    -- Going left, the fraction stood on becomes the right neighbor.
    · rw [take_turn_of_pos h]
      refine ⟨ih.below, h, ?_⟩
      dsimp only
      rw [Nat.add_mul, Nat.mul_add]
      omega
    -- Going right, it becomes the left neighbor, which is at most the number.
    · rw [take_turn_of_neg h]
      refine ⟨not_lt.mp h, ih.above, ?_⟩
      dsimp only
      rw [Nat.add_mul, Nat.mul_add]
      omega

/-- **Step.** While the right neighbor is still 1/0, the left neighbor just
counts the steps. -/
private theorem count_up {x : ℝ} (h0 : 0 ≤ x) :
    ∀ n : Nat, (walk x n).right_bottom = 0 →
      (walk x n).left_top = n ∧ (walk x n).left_bottom = 1
  | 0 => fun _ => ⟨rfl, rfl⟩
  | n + 1 => by
    have ih := count_up h0 n
    have hs := straddles_walk h0 n
    have hpos := left_bottom_pos hs
    rw [walk_succ]
    by_cases h : turns_left x n
    -- A left turn gives the right neighbor a real bottom.
    · rw [take_turn_of_pos h]
      dsimp only
      intro hz
      omega
    -- A right turn adds 1 to the left neighbor's top.
    · rw [take_turn_of_neg h]
      dsimp only
      intro hz
      obtain ⟨h1, h2⟩ := ih hz
      have hu := hs.unit
      rw [hz, h2, Nat.mul_one, Nat.mul_zero] at hu
      omega

/-- **Step.** Once the steps have passed the number, the right neighbor has a
real bottom. -/
private theorem right_bottom_pos {x : ℝ} (h0 : 0 ≤ x) {n : Nat}
    (hn : x < (n : ℝ)) : 0 < (walk x n).right_bottom := by
  by_contra hc
  obtain ⟨h1, h2⟩ := count_up h0 n (by omega)
  -- Otherwise the left neighbor would be n/1, which is above the number.
  have hb := (straddles_walk h0 n).below
  rw [h1, h2, Nat.cast_one, mul_one] at hb
  linarith

/-- **Routine.** The steps pass the number from the step after its whole part on. -/
private theorem passed {x : ℝ} (h0 : 0 ≤ x) (k : Nat) : x < ((⌊x⌋₊ + 1 + k : Nat) : ℝ) := by
  have h := Nat.lt_floor_add_one x
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  linarith

/-- **Key.** From then on the bottoms grow by at least 1 at every step. -/
private theorem bottom_grows {x : ℝ} (h0 : 0 ≤ x) :
    ∀ k : Nat, k + 2 ≤ (walk x (⌊x⌋₊ + 1 + k)).standing_bottom
  | 0 => by
    have h1 := left_bottom_pos (straddles_walk h0 (⌊x⌋₊ + 1 + 0))
    have h2 := right_bottom_pos h0 (passed h0 0)
    unfold Neighbors.standing_bottom
    omega
  | k + 1 => by
    have ih := bottom_grows h0 k
    have h1 := left_bottom_pos (straddles_walk h0 (⌊x⌋₊ + 1 + k))
    have h2 := right_bottom_pos h0 (passed h0 k)
    rw [← Nat.add_assoc, walk_succ]
    unfold Neighbors.standing_bottom at ih
    -- Either turn adds one of the two neighbors' bottoms, each at least 1.
    by_cases h : turns_left x (⌊x⌋₊ + 1 + k)
    · rw [take_turn_of_pos h]
      dsimp only [Neighbors.standing_bottom]
      omega
    · rw [take_turn_of_neg h]
      dsimp only [Neighbors.standing_bottom]
      omega

/-- **Key.** Once the right neighbor has a real bottom, the number is within one
part in the bottom of the fraction being stood on. -/
private theorem trail_close {x : ℝ} {s : Neighbors} (h : Straddles x s)
    (hr : 0 < s.right_bottom) :
    |x - (s.standing_top : ℝ) / (s.standing_bottom : ℝ)| ≤ 1 / (s.standing_bottom : ℝ) := by
  have hl : (1 : ℝ) ≤ s.left_bottom := by exact_mod_cast left_bottom_pos h
  have hr' : (1 : ℝ) ≤ s.right_bottom := by exact_mod_cast hr
  have hu : (s.right_top : ℝ) * s.left_bottom = s.left_top * s.right_bottom + 1 := by
    exact_mod_cast h.unit
  -- The gaps to the two neighbors, multiplied out by the bottoms, are not negative
  have hgl : 0 ≤ x * (s.left_bottom : ℝ) - s.left_top := sub_nonneg.mpr h.below
  have hgr : 0 < (s.right_top : ℝ) - x * s.right_bottom := sub_pos.mpr h.above
  have hB : (0 : ℝ) < (s.standing_bottom : ℝ) := by
    unfold Neighbors.standing_bottom
    push_cast
    linarith
  have heq : x - (s.standing_top : ℝ) / (s.standing_bottom : ℝ) =
      (x * (s.standing_bottom : ℝ) - s.standing_top) / (s.standing_bottom : ℝ) := by
    rw [sub_div, mul_div_cancel_right₀ _ hB.ne']
  rw [heq, abs_div, abs_of_pos hB, div_le_div_iff_of_pos_right hB]
  unfold Neighbors.standing_top Neighbors.standing_bottom
  push_cast
  -- and each is at most 1, because weighted by the bottoms they add to exactly 1.
  have hl1 : x * (s.left_bottom : ℝ) - s.left_top ≤ 1 := by
    nlinarith [mul_pos hgr (lt_of_lt_of_le one_pos hl), mul_nonneg hgl (sub_nonneg.mpr hr')]
  have hr1 : (s.right_top : ℝ) - x * s.right_bottom ≤ 1 := by
    nlinarith [mul_nonneg hgl (le_trans zero_le_one hr'), mul_nonneg hgr.le (sub_nonneg.mpr hl)]
  rw [abs_le]
  constructor <;> linarith

/-- The claim `trail_closes_in`. -/
theorem trail_closes_in_holds : trail_closes_in := by
  intro x h0 ε hε
  -- Go far enough that one part in the bottom is smaller than the distance asked for.
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨⌊x⌋₊ + 1 + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = ⌊x⌋₊ + 1 + k := ⟨n - (⌊x⌋₊ + 1), by omega⟩
  have hclose := trail_close (straddles_walk h0 _) (right_bottom_pos h0 (passed h0 k))
  have hgrow : K + 1 ≤ (walk x (⌊x⌋₊ + 1 + k)).standing_bottom := by
    have := bottom_grows h0 k
    omega
  have hgrow' : (K : ℝ) + 1 ≤ ((walk x (⌊x⌋₊ + 1 + k)).standing_bottom : ℝ) := by
    exact_mod_cast hgrow
  have hpart := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < K + 1) hgrow'
  unfold trail
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  linarith

/-- **Step.** The same turns give the same walk. -/
private theorem same_walk {x y : ℝ} (h : ∀ n : Nat, turns_left x n ↔ turns_left y n) :
    ∀ n : Nat, walk x n = walk y n
  | 0 => rfl
  | n + 1 => congrArg₂ Neighbors.take_turn (same_walk h n) (propext (h n))

/-- The claim `turns_determine_number`. -/
theorem turns_determine_number_holds : turns_determine_number := by
  intro x y hx0 hy0 hturns
  by_contra hne
  -- If the numbers differed, take half the distance between them.
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := trail_closes_in_holds x hx0 (|x - y| / 2) (half_pos hd)
  obtain ⟨M, hM⟩ := trail_closes_in_holds y hy0 (|x - y| / 2) (half_pos hd)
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

/-! ## The whole-line trails -/

/-- The number is at or above its left neighbor and strictly below its right
one, and the neighbors' cross products differ by exactly 1. -/
private structure LineStraddles (x : ℝ) (s : LineNeighbors) : Prop where
  below : (s.left_top : ℝ) ≤ x * (s.left_bottom : ℝ)
  above : x * (s.right_bottom : ℝ) < (s.right_top : ℝ)
  unit : s.right_top * (s.left_bottom : ℤ) = s.left_top * (s.right_bottom : ℤ) + 1

/-- **Routine.** One step of the whole-line walk is a turn, left or right as the number says. -/
private theorem line_walk_succ (x : ℝ) (n : Nat) :
    line_walk x (n + 1) = (line_walk x n).take_turn (line_turns_left x (n + 1)) := rfl

/-- **Routine.** Going left, the fraction stood on becomes the right neighbor. -/
private theorem line_take_turn_of_pos {s : LineNeighbors} {p : Prop} (h : p) :
    s.take_turn p = ⟨s.left_top, s.left_bottom, s.standing_top, s.standing_bottom⟩ := by
  rw [LineNeighbors.take_turn, if_pos h]

/-- **Routine.** Going right, the fraction stood on becomes the left neighbor. -/
private theorem line_take_turn_of_neg {s : LineNeighbors} {p : Prop} (h : ¬ p) :
    s.take_turn p = ⟨s.standing_top, s.standing_bottom, s.right_top, s.right_bottom⟩ := by
  rw [LineNeighbors.take_turn, if_neg h]

/-- **Key.** The whole-line walk always straddles the number. -/
private theorem line_straddles_walk (x : ℝ) : ∀ n : Nat, LineStraddles x (line_walk x n)
  | 0 => by
    by_cases h : x < 0
    -- Below 0, the walk starts between -1/0 and 0/1,
    · simp only [line_walk, if_pos h]
      exact ⟨by simp, by simpa using h, by norm_num⟩
    -- and otherwise between 0/1 and 1/0.
    · simp only [line_walk, if_neg h]
      exact ⟨by simpa using not_lt.mp h, by simp, by norm_num⟩
  | n + 1 => by
    have ih := line_straddles_walk x n
    have hu := ih.unit
    rw [line_walk_succ]
    by_cases h : line_turns_left x (n + 1)
    -- Going left, the fraction stood on becomes the right neighbor.
    · have h' : x * ((line_walk x n).standing_bottom : ℝ) <
          ((line_walk x n).standing_top : ℝ) := by simpa only [line_turns_left] using h
      rw [line_take_turn_of_pos h]
      refine ⟨ih.below, h', ?_⟩
      dsimp only [LineNeighbors.standing_top, LineNeighbors.standing_bottom]
      push_cast
      linear_combination hu
    -- Going right, it becomes the left neighbor, which is at most the number.
    · have h' : ¬ x * ((line_walk x n).standing_bottom : ℝ) <
          ((line_walk x n).standing_top : ℝ) := by simpa only [line_turns_left] using h
      rw [line_take_turn_of_neg h]
      refine ⟨not_lt.mp h', ih.above, ?_⟩
      dsimp only [LineNeighbors.standing_top, LineNeighbors.standing_bottom]
      push_cast
      linear_combination hu

/-- **Step.** While the right neighbor is still 1/0, the left neighbor counts the steps up. -/
private theorem line_count_up (x : ℝ) :
    ∀ n : Nat, (line_walk x n).right_bottom = 0 →
      (line_walk x n).left_top = n ∧ (line_walk x n).left_bottom = 1
  | 0 => by by_cases h : x < 0 <;> simp [line_walk, h]
  | n + 1 => by
    have ih := line_count_up x n
    have hu := (line_straddles_walk x n).unit
    rw [line_walk_succ]
    by_cases h : line_turns_left x (n + 1)
    -- A left turn gives the right neighbor a real bottom (both bottoms 0 is impossible).
    · rw [line_take_turn_of_pos h]
      dsimp only [LineNeighbors.standing_bottom]
      intro hz
      rw [show (line_walk x n).left_bottom = 0 by omega,
        show (line_walk x n).right_bottom = 0 by omega] at hu
      simp at hu
    -- A right turn adds 1 to the left neighbor's top.
    · rw [line_take_turn_of_neg h]
      dsimp only [LineNeighbors.standing_top, LineNeighbors.standing_bottom]
      intro hz
      obtain ⟨h1, h2⟩ := ih hz
      rw [hz, h2] at hu
      simp at hu
      refine ⟨?_, by omega⟩
      omega

/-- **Step.** While the left neighbor is still -1/0, the right neighbor counts the steps down. -/
private theorem line_count_down (x : ℝ) :
    ∀ n : Nat, (line_walk x n).left_bottom = 0 →
      (line_walk x n).right_top = -n ∧ (line_walk x n).right_bottom = 1
  | 0 => by by_cases h : x < 0 <;> simp [line_walk, h]
  | n + 1 => by
    have ih := line_count_down x n
    have hu := (line_straddles_walk x n).unit
    rw [line_walk_succ]
    by_cases h : line_turns_left x (n + 1)
    -- A left turn adds -1 to the right neighbor's top.
    · rw [line_take_turn_of_pos h]
      dsimp only [LineNeighbors.standing_top, LineNeighbors.standing_bottom]
      intro hz
      obtain ⟨h1, h2⟩ := ih hz
      rw [hz, h2] at hu
      simp at hu
      refine ⟨?_, by omega⟩
      omega
    -- A right turn gives the left neighbor a real bottom (both bottoms 0 is impossible).
    · rw [line_take_turn_of_neg h]
      dsimp only [LineNeighbors.standing_bottom]
      intro hz
      rw [show (line_walk x n).left_bottom = 0 by omega,
        show (line_walk x n).right_bottom = 0 by omega] at hu
      simp at hu

/-- **Step.** Once the steps have passed the number upward, the right neighbor has a real bottom. -/
private theorem line_right_bottom_pos {x : ℝ} {n : Nat} (hn : x < (n : ℝ)) :
    0 < (line_walk x n).right_bottom := by
  by_contra hc
  obtain ⟨h1, h2⟩ := line_count_up x n (by omega)
  -- Otherwise the left neighbor would be n/1, which is above the number.
  have hb := (line_straddles_walk x n).below
  rw [h1, h2] at hb
  push_cast at hb
  linarith

/-- **Step.** Once the steps have passed the number downward, the left neighbor has a real
bottom. -/
private theorem line_left_bottom_pos {x : ℝ} {n : Nat} (hn : -(n : ℝ) < x) :
    0 < (line_walk x n).left_bottom := by
  by_contra hc
  obtain ⟨h1, h2⟩ := line_count_down x n (by omega)
  -- Otherwise the right neighbor would be -n/1, which is below the number.
  have hb := (line_straddles_walk x n).above
  rw [h1, h2] at hb
  push_cast at hb
  linarith

/-- **Routine.** The steps pass the number both ways from the step after the whole part of its
size on. -/
private theorem line_passed (x : ℝ) (k : Nat) :
    x < ((⌈|x|⌉₊ + 1 + k : Nat) : ℝ) ∧ -((⌈|x|⌉₊ + 1 + k : Nat) : ℝ) < x := by
  have h1 := Nat.le_ceil |x|
  have h2 := le_abs_self x
  have h3 := neg_le_abs x
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  constructor <;> linarith

/-- **Key.** From then on the bottoms grow by at least 1 at every step. -/
private theorem line_bottom_grows (x : ℝ) :
    ∀ k : Nat, k + 2 ≤ (line_walk x (⌈|x|⌉₊ + 1 + k)).standing_bottom
  | 0 => by
    have h1 := line_left_bottom_pos (line_passed x 0).2
    have h2 := line_right_bottom_pos (line_passed x 0).1
    unfold LineNeighbors.standing_bottom
    omega
  | k + 1 => by
    have ih := line_bottom_grows x k
    have h1 := line_left_bottom_pos (line_passed x k).2
    have h2 := line_right_bottom_pos (line_passed x k).1
    rw [← Nat.add_assoc, line_walk_succ]
    unfold LineNeighbors.standing_bottom at ih
    -- Either turn adds one of the two neighbors' bottoms, each at least 1.
    by_cases h : line_turns_left x (⌈|x|⌉₊ + 1 + k + 1)
    · rw [line_take_turn_of_pos h]
      dsimp only [LineNeighbors.standing_bottom]
      omega
    · rw [line_take_turn_of_neg h]
      dsimp only [LineNeighbors.standing_bottom]
      omega

/-- **Key.** Once both neighbors have real bottoms, the number is within one part in the bottom of
the fraction being stood on. -/
private theorem line_trail_close {x : ℝ} {s : LineNeighbors} (h : LineStraddles x s)
    (hl0 : 0 < s.left_bottom) (hr : 0 < s.right_bottom) :
    |x - (s.standing_top : ℝ) / (s.standing_bottom : ℝ)| ≤ 1 / (s.standing_bottom : ℝ) := by
  have hl : (1 : ℝ) ≤ s.left_bottom := by exact_mod_cast hl0
  have hr' : (1 : ℝ) ≤ s.right_bottom := by exact_mod_cast hr
  have hu : (s.right_top : ℝ) * s.left_bottom = s.left_top * s.right_bottom + 1 := by
    exact_mod_cast h.unit
  -- The gaps to the two neighbors, multiplied out by the bottoms, are not negative
  have hgl : 0 ≤ x * (s.left_bottom : ℝ) - s.left_top := sub_nonneg.mpr h.below
  have hgr : 0 < (s.right_top : ℝ) - x * s.right_bottom := sub_pos.mpr h.above
  have hB : (0 : ℝ) < (s.standing_bottom : ℝ) := by
    unfold LineNeighbors.standing_bottom
    push_cast
    linarith
  have heq : x - (s.standing_top : ℝ) / (s.standing_bottom : ℝ) =
      (x * (s.standing_bottom : ℝ) - s.standing_top) / (s.standing_bottom : ℝ) := by
    rw [sub_div, mul_div_cancel_right₀ _ hB.ne']
  rw [heq, abs_div, abs_of_pos hB, div_le_div_iff_of_pos_right hB]
  unfold LineNeighbors.standing_top LineNeighbors.standing_bottom
  push_cast
  -- and each is at most 1, because weighted by the bottoms they add to exactly 1.
  have hl1 : x * (s.left_bottom : ℝ) - s.left_top ≤ 1 := by
    nlinarith [mul_pos hgr (lt_of_lt_of_le one_pos hl), mul_nonneg hgl (sub_nonneg.mpr hr')]
  have hr1 : (s.right_top : ℝ) - x * s.right_bottom ≤ 1 := by
    nlinarith [mul_nonneg hgl (le_trans zero_le_one hr'), mul_nonneg hgr.le (sub_nonneg.mpr hl)]
  rw [abs_le]
  constructor <;> linarith

/-- The claim `line_trail_closes_in`. -/
theorem line_trail_closes_in_holds : line_trail_closes_in := by
  intro x ε hε
  -- Go far enough that one part in the bottom is smaller than the distance asked for.
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨⌈|x|⌉₊ + 1 + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = ⌈|x|⌉₊ + 1 + k := ⟨n - (⌈|x|⌉₊ + 1), by omega⟩
  have hclose := line_trail_close (line_straddles_walk x _)
    (line_left_bottom_pos (line_passed x k).2) (line_right_bottom_pos (line_passed x k).1)
  have hgrow : K + 1 ≤ (line_walk x (⌈|x|⌉₊ + 1 + k)).standing_bottom := by
    have := line_bottom_grows x k
    omega
  have hgrow' : (K : ℝ) + 1 ≤ ((line_walk x (⌈|x|⌉₊ + 1 + k)).standing_bottom : ℝ) := by
    exact_mod_cast hgrow
  have hpart := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < K + 1) hgrow'
  unfold line_trail
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  linarith

/-- **Step.** The same turns give the same whole-line walk. -/
private theorem same_line_walk {x y : ℝ}
    (h : ∀ n : Nat, line_turns_left x n ↔ line_turns_left y n) :
    ∀ n : Nat, line_walk x n = line_walk y n
  | 0 => by
    have h0 : x < 0 ↔ y < 0 := h 0
    by_cases hx : x < 0
    · simp only [line_walk, if_pos hx, if_pos (h0.mp hx)]
    · simp only [line_walk, if_neg hx, if_neg (fun hy => hx (h0.mpr hy))]
  | n + 1 => by
    rw [line_walk_succ, line_walk_succ]
    exact congrArg₂ LineNeighbors.take_turn (same_line_walk h n) (propext (h (n + 1)))

/-- The claim `line_turns_determine_number`. -/
theorem line_turns_determine_number_holds : line_turns_determine_number := by
  intro x y hturns
  by_contra hne
  -- If the numbers differed, take half the distance between them.
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := line_trail_closes_in_holds x (|x - y| / 2) (half_pos hd)
  obtain ⟨M, hM⟩ := line_trail_closes_in_holds y (|x - y| / 2) (half_pos hd)
  -- Far enough along, the one shared trail is closer than that to both,
  have h1 := hN (N + M) (Nat.le_add_right N M)
  have h2 := hM (N + M) (Nat.le_add_left M N)
  have hsame : line_trail x (N + M) = line_trail y (N + M) := by
    unfold line_trail
    rw [same_line_walk hturns]
  rw [hsame] at h1
  rw [abs_sub_comm] at h2
  -- which is impossible.
  have h3 := abs_sub_le x (line_trail y (N + M) : ℝ) y
  linarith

end RNS.RationalPyramid

#print axioms RNS.RationalPyramid.pairs_fill_holds
#print axioms RNS.RationalPyramid.room_has_one_start_holds
#print axioms RNS.RationalPyramid.pair_has_one_middle_holds
#print axioms RNS.RationalPyramid.start_and_multiple_holds
#print axioms RNS.RationalPyramid.endless_skips_one_value_holds
#print axioms RNS.RationalPyramid.pyramid_listed_holds
#print axioms RNS.RationalPyramid.trail_closes_in_holds
#print axioms RNS.RationalPyramid.turns_determine_number_holds
#print axioms RNS.RationalPyramid.stretches_match_holds
#print axioms RNS.RationalPyramid.line_in_copies_holds
#print axioms RNS.RationalPyramid.stretch_matches_line_holds
#print axioms RNS.RationalPyramid.line_trail_closes_in_holds
#print axioms RNS.RationalPyramid.line_turns_determine_number_holds
