/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.CollatzHub.Conclusions
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic

/-!
# Proofs for CollatzHub

Status: all seventeen claims built clean on GitHub, 2026-11-24; `#print axioms`
shows only the standard axioms.

Most claims are remainder bookkeeping: unfold the two maps, split on each
`if`, and let `omega` check the linear arithmetic in every case. The run
formula is an induction on the run length (one factor of 2 traded for one
factor of 3 per loop), and exit pairing follows from it: both runs end on
`3^k·m` or `3^(k+1)·m`, and when `3^k·m` leaves remainder 1 on division by 4
the next loop sends both to `(3^(k+1)·m + 1)/4`.
-/

namespace RNS.CollatzHub

theorem hubIter_zero (n : Nat) : hubIter 0 n = n := rfl

theorem hubIter_succ (k n : Nat) : hubIter (k + 1) n = hubIter k (hubStep n) := rfl

theorem hubIter_one (n : Nat) : hubIter 1 n = hubStep n := rfl

theorem hubIter_add (a b n : Nat) : hubIter (a + b) n = hubIter b (hubIter a n) := by
  induction a generalizing n with
  | zero => rw [Nat.zero_add, hubIter_zero]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [hubIter_succ]
    exact ih _

theorem hubStep_double (t : Nat) : hubStep (2 * t) = 3 * t := by
  unfold hubStep
  split_ifs <;> omega

theorem hubStep_triple (x : Nat) (hx : x % 4 = 1) : hubStep (3 * x) = hubStep x := by
  unfold hubStep
  split_ifs <;> omega

theorem run (k m : Nat) : hubIter k (2 ^ k * m) = 3 ^ k * m := by
  induction k generalizing m with
  | zero => simp [hubIter_zero]
  | succ k ih =>
    rw [hubIter_succ, show (2 : Nat) ^ (k + 1) * m = 2 * (2 ^ k * m) by ring, hubStep_double,
      show 3 * (2 ^ k * m) = 2 ^ k * (3 * m) by ring, ih]
    ring

theorem hub_step_tracks_collatz_holds : hub_step_tracks_collatz := by
  unfold hub_step_tracks_collatz
  intro n hn
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (unfold col hubStep; split_ifs <;> omega)

theorem run_formula_holds : run_formula := by
  unfold run_formula
  exact run

theorem exit_pairing_holds : exit_pairing := by
  unfold exit_pairing
  intro k m h
  have h1 : hubIter (k + 2) (2 ^ (k + 1) * m) = hubStep (3 ^ (k + 1) * m) := by
    rw [show k + 2 = (k + 1) + 1 by omega, hubIter_add, run, hubIter_one]
  have h2 : hubIter (k + 1) (2 ^ k * m) = hubStep (3 ^ k * m) := by
    rw [hubIter_add, run, hubIter_one]
  rw [h1, h2, show 3 ^ (k + 1) * m = 3 * (3 ^ k * m) by ring]
  exact hubStep_triple _ h

theorem predecessors_complete_holds : predecessors_complete := by
  unfold predecessors_complete
  intro u v h
  subst h
  unfold hubStep
  split_ifs <;> omega

theorem ladder_entry_holds : ladder_entry := by
  unfold ladder_entry
  intro v hv
  refine ⟨?_, by omega⟩
  unfold hubStep
  split_ifs <;> omega

theorem ladder_cycle_holds : ladder_cycle := by
  unfold ladder_cycle
  intro v hv
  omega

theorem run_entry_holds : run_entry := by
  unfold run_entry
  exact hubStep_double

theorem pairing_is_ladder_holds : pairing_is_ladder := by
  unfold pairing_is_ladder
  intro j
  refine ⟨?_, ?_⟩
  · unfold hubStep
    split_ifs <;> omega
  · show hubIter 0 (hubStep (hubStep (8 * j + 2))) = 3 * j + 1
    rw [hubIter_zero, show 8 * j + 2 = 2 * (4 * j + 1) by ring, hubStep_double]
    unfold hubStep
    split_ifs <;> omega

theorem up_only_on_bad_loop_holds : up_only_on_bad_loop := by
  unfold up_only_on_bad_loop
  intro n h
  unfold hubStep at h
  split_ifs at h <;> omega

theorem funnel_trunk_holds : funnel_trunk := by
  unfold funnel_trunk
  intro u P hP h3 h hlt
  subst h
  unfold hubStep at *
  split_ifs at * <;> omega

theorem fair_block_holds : fair_block := by
  unfold fair_block
  intro k
  unfold hubStep
  split_ifs <;> omega

end RNS.CollatzHub

/-! ## The counting formula -/

namespace RNS.CollatzHub

theorem hubIter_succ' (k u : Nat) : hubIter (k + 1) u = hubStep (hubIter k u) := by
  rw [hubIter_add, hubIter_one]

theorem preds (u v : Nat) (h : hubStep u = v) :
    u = 4 * v - 1 ∨ (v % 3 = 0 ∧ 3 * u = 2 * v) ∨ (v % 3 = 1 ∧ 3 * u = 4 * v - 1) := by
  have hc := predecessors_complete_holds
  unfold predecessors_complete at hc
  exact hc u v h

theorem mem_ancBelow (B u v : Nat) : u ∈ ancBelow B v ↔ reachesBelow B u v := by
  classical
  unfold ancBelow
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨k, -, hk⟩ := h
    have h0 := hk 0 (Nat.zero_le _)
    rwa [hubIter_zero] at h0

theorem reachesBelow_self {B v : Nat} (hv : v < B) : reachesBelow B v v := by
  refine ⟨0, hubIter_zero v, fun j hj => ?_⟩
  have hj0 : j = 0 := by omega
  rw [hj0, hubIter_zero]
  exact hv

theorem reachesBelow_step {B u p v : Nat} (h : reachesBelow B u p) (hs : hubStep p = v)
    (hv : v < B) : reachesBelow B u v := by
  obtain ⟨k, hk, hb⟩ := h
  refine ⟨k + 1, by rw [hubIter_succ', hk, hs], fun j hj => ?_⟩
  rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
  · exact hb j (by omega)
  · have hjk : j = k + 1 := by omega
    rw [hjk, hubIter_succ', hk, hs]
    exact hv

theorem reachesBelow_cases {B u v : Nat} (h : reachesBelow B u v) :
    u = v ∨ ∃ p, hubStep p = v ∧ reachesBelow B u p := by
  obtain ⟨k, hk, hb⟩ := h
  cases k with
  | zero => exact Or.inl ((hubIter_zero u).symm.trans hk)
  | succ k =>
    refine Or.inr ⟨hubIter k u, ?_, k, rfl, fun j hj => hb j (by omega)⟩
    rw [← hubIter_succ', hk]

theorem hit_twice {u v a b : Nat} (ha : hubIter a u = v) (hb : hubIter b u = v) (hab : a < b) :
    hubIter (b - a - 1 + 1) v = v := by
  have hsplit : a + (b - a - 1 + 1) = b := by omega
  calc hubIter (b - a - 1 + 1) v = hubIter (b - a - 1 + 1) (hubIter a u) := by rw [ha]
    _ = hubIter (a + (b - a - 1 + 1)) u := (hubIter_add a (b - a - 1 + 1) u).symm
    _ = hubIter b u := congrArg (fun t => hubIter t u) hsplit
    _ = v := hb

theorem self_mem {B v : Nat} (hv : v < B) : v ∈ ancBelow B v := by
  rw [mem_ancBelow]
  exact reachesBelow_self hv

theorem mem_of_pred {B u p v : Nat} (h : u ∈ ancBelow B p) (hs : hubStep p = v) (hv : v < B) :
    u ∈ ancBelow B v := by
  rw [mem_ancBelow] at h ⊢
  exact reachesBelow_step h hs hv

theorem not_mem_pred {B v p : Nat} (nc : ∀ k, hubIter (k + 1) v ≠ v) (hs : hubStep p = v) :
    v ∉ ancBelow B p := by
  intro h
  rw [mem_ancBelow] at h
  obtain ⟨k, hk, -⟩ := h
  exact nc k (by rw [hubIter_succ', hk, hs])

theorem disjoint_preds {B v p q : Nat} (nc : ∀ k, hubIter (k + 1) v ≠ v)
    (hp : hubStep p = v) (hq : hubStep q = v) (hpq : p ≠ q) :
    Disjoint (ancBelow B p) (ancBelow B q) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  rw [mem_ancBelow] at hu hu'
  obtain ⟨a, ha, -⟩ := hu
  obtain ⟨b, hb, -⟩ := hu'
  have ha' : hubIter (a + 1) u = v := by rw [hubIter_succ', ha, hp]
  have hb' : hubIter (b + 1) u = v := by rw [hubIter_succ', hb, hq]
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact nc _ (hit_twice ha' hb' (by omega))
  · rw [h] at ha
    exact hpq (ha.symm.trans hb)
  · exact nc _ (hit_twice hb' ha' (by omega))

theorem mem_cases {B u v : Nat} (h : u ∈ ancBelow B v) :
    u = v ∨ u ∈ ancBelow B (4 * v - 1) ∨ (v % 3 = 0 ∧ u ∈ ancBelow B (2 * v / 3)) ∨
      (v % 3 = 1 ∧ u ∈ ancBelow B ((4 * v - 1) / 3)) := by
  rw [mem_ancBelow] at h
  rcases reachesBelow_cases h with h | ⟨p, hs, hr⟩
  · exact Or.inl h
  · rw [← mem_ancBelow] at hr
    rcases preds p v hs with h1 | ⟨h0, h2⟩ | ⟨h0, h2⟩
    · rw [h1] at hr
      exact Or.inr (Or.inl hr)
    · have hp : p = 2 * v / 3 := by omega
      rw [hp] at hr
      exact Or.inr (Or.inr (Or.inl ⟨h0, hr⟩))
    · have hp : p = (4 * v - 1) / 3 := by omega
      rw [hp] at hr
      exact Or.inr (Or.inr (Or.inr ⟨h0, hr⟩))

theorem counting_step_holds : counting_step := by
  unfold counting_step
  intro B v hv nc
  have hv1 : 1 ≤ v := by
    by_contra hcon
    have h0 : v = 0 := by omega
    subst h0
    exact nc 0 (by decide)
  have hL : hubStep (4 * v - 1) = v := by
    unfold hubStep
    split_ifs <;> omega
  have hR : v % 3 = 0 → hubStep (2 * v / 3) = v := by
    intro h0
    rw [show 2 * v / 3 = 2 * (v / 3) by omega, hubStep_double]
    omega
  have hD : v % 3 = 1 → hubStep ((4 * v - 1) / 3) = v := by
    intro h1
    unfold hubStep
    split_ifs <;> omega
  have key : ∀ u, u ∈ ancBelow B v ↔ (u = v ∨ u ∈ ancBelow B (4 * v - 1) ∨
      (v % 3 = 0 ∧ u ∈ ancBelow B (2 * v / 3)) ∨
      (v % 3 = 1 ∧ u ∈ ancBelow B ((4 * v - 1) / 3))) := by
    intro u
    constructor
    · exact mem_cases
    · rintro (h | h | ⟨h0, h⟩ | ⟨h1, h⟩)
      · rw [h]
        exact self_mem hv
      · exact mem_of_pred h hL hv
      · exact mem_of_pred h (hR h0) hv
      · exact mem_of_pred h (hD h1) hv
  rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h3 | h3 | h3
  · have hR' := hR h3
    have heq : ancBelow B v = insert v (ancBelow B (4 * v - 1) ∪ ancBelow B (2 * v / 3)) := by
      ext u
      rw [key u, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro (h | h | ⟨-, h⟩ | ⟨h1, -⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd h1 (by omega)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨h3, h⟩))
    have hne : 4 * v - 1 ≠ 2 * v / 3 := by omega
    have hnot : v ∉ ancBelow B (4 * v - 1) ∪ ancBelow B (2 * v / 3) := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact not_mem_pred nc hL h
      · exact not_mem_pred nc hR' h
    rw [heq, Finset.card_insert_of_notMem hnot,
      Finset.card_union_of_disjoint (disjoint_preds nc hL hR' hne), if_pos h3,
      if_neg (show ¬ (v % 3 = 1) by omega)]
    omega
  · have hD' := hD h3
    have heq : ancBelow B v =
        insert v (ancBelow B (4 * v - 1) ∪ ancBelow B ((4 * v - 1) / 3)) := by
      ext u
      rw [key u, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro (h | h | ⟨h0, -⟩ | ⟨-, h⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd h0 (by omega)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr ⟨h3, h⟩))
    have hne : 4 * v - 1 ≠ (4 * v - 1) / 3 := by omega
    have hnot : v ∉ ancBelow B (4 * v - 1) ∪ ancBelow B ((4 * v - 1) / 3) := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact not_mem_pred nc hL h
      · exact not_mem_pred nc hD' h
    rw [heq, Finset.card_insert_of_notMem hnot,
      Finset.card_union_of_disjoint (disjoint_preds nc hL hD' hne),
      if_neg (show ¬ (v % 3 = 0) by omega), if_pos h3]
    omega
  · have heq : ancBelow B v = insert v (ancBelow B (4 * v - 1)) := by
      ext u
      rw [key u, Finset.mem_insert]
      constructor
      · rintro (h | h | ⟨h0, -⟩ | ⟨h1, -⟩)
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h0 (by omega)
        · exact absurd h1 (by omega)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    rw [heq, Finset.card_insert_of_notMem (not_mem_pred nc hL),
      if_neg (show ¬ (v % 3 = 0) by omega), if_neg (show ¬ (v % 3 = 1) by omega)]
    omega

theorem count_zero_at_ceiling_holds : count_zero_at_ceiling := by
  unfold count_zero_at_ceiling
  intro B v hBv
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_ancBelow] at hu
  obtain ⟨k, hk, hb⟩ := hu
  have hlt := hb k (Nat.le_refl k)
  rw [hk] at hlt
  omega

end RNS.CollatzHub

/-! ## The unrolled ladder sum -/

namespace RNS.CollatzHub

theorem rung_zero (v : Nat) : rung v 0 = v := rfl

theorem rung_succ (v i : Nat) : rung v (i + 1) = rung (4 * v - 1) i := rfl

theorem rung_hub_value_holds : rung_hub_value := by
  unfold rung_hub_value
  intro v i
  induction i generalizing v with
  | zero => intro hv; rw [rung_zero, Nat.pow_zero, Nat.one_mul]
  | succ i ih =>
    intro hv
    rw [rung_succ, ih (4 * v - 1) (by omega), show 6 * (4 * v - 1) - 2 = 4 * (6 * v - 2) by omega]
    generalize 6 * v - 2 = w
    ring

/-- A value on the ladder above `v` that cycles would bring `v` round too. -/
theorem no_cycle_ladder {v : Nat} (hv1 : 1 ≤ v) (nc : ∀ k, hubIter (k + 1) v ≠ v) :
    ∀ k, hubIter (k + 1) (4 * v - 1) ≠ 4 * v - 1 := by
  intro k hk
  have hL : hubStep (4 * v - 1) = v := by
    unfold hubStep
    split_ifs <;> omega
  apply nc k
  calc hubIter (k + 1) v = hubIter (k + 1) (hubIter 1 (4 * v - 1)) := by rw [hubIter_one, hL]
    _ = hubIter (1 + (k + 1)) (4 * v - 1) := (hubIter_add 1 (k + 1) _).symm
    _ = hubIter ((k + 1) + 1) (4 * v - 1) := by rw [Nat.add_comm 1 (k + 1)]
    _ = hubIter 1 (hubIter (k + 1) (4 * v - 1)) := hubIter_add (k + 1) 1 _
    _ = v := by rw [hk, hubIter_one, hL]

theorem ladder_sum_holds : ladder_sum := by
  unfold ladder_sum
  intro B v L
  induction L generalizing v with
  | zero =>
    intro _ hB _
    rw [rung_zero] at hB
    rw [Finset.range_zero, Finset.sum_empty]
    have hz := count_zero_at_ceiling_holds
    unfold count_zero_at_ceiling at hz
    exact hz B v hB
  | succ L ih =>
    intro hlt hB nc
    have hv : v < B := by
      have h0 := hlt 0 (Nat.succ_pos L)
      rwa [rung_zero] at h0
    have hv1 : 1 ≤ v := by
      by_contra hcon
      have h0 : v = 0 := by omega
      subst h0
      exact nc 0 (by decide)
    have hstep := counting_step_holds
    unfold counting_step at hstep
    have ih' := ih (4 * v - 1) (fun i hi => by rw [← rung_succ]; exact hlt (i + 1) (by omega))
      (by rw [← rung_succ]; exact hB) (no_cycle_ladder hv1 nc)
    rw [Finset.sum_range_succ', hstep B v hv nc, ih']
    simp only [rung_succ, rung_zero, rungCount]
    ring

end RNS.CollatzHub

/-! ## Smaller peaks inside a mountain -/

namespace RNS.CollatzHub

theorem reach_back {B u q v : Nat} (hs : hubStep u = q) (hu : u < B) (h : reachesBelow B q v) :
    reachesBelow B u v := by
  obtain ⟨k, hk, hb⟩ := h
  refine ⟨k + 1, by rw [hubIter_succ, hs, hk], fun j hj => ?_⟩
  rcases j with _ | j
  · rw [hubIter_zero]
    exact hu
  · rw [hubIter_succ, hs]
    exact hb j (by omega)

theorem sub_peak_rule_holds : sub_peak_rule := by
  unfold sub_peak_rule
  intro B v q hq
  have hqB : q < B := by
    rw [mem_ancBelow] at hq
    obtain ⟨k, -, hb⟩ := hq
    have h0 := hb 0 (Nat.zero_le _)
    rwa [hubIter_zero] at h0
  constructor
  · intro h6
    have hstep : hubStep (2 * q / 3) = q := by
      rw [show 2 * q / 3 = 2 * (q / 3) by omega, hubStep_double]
      omega
    have hmem : 2 * q / 3 ∈ ancBelow B v := by
      rw [mem_ancBelow] at hq ⊢
      exact reach_back hstep (by omega) hq
    exact ⟨by omega, 2 * q / 3, hmem, by omega, hstep⟩
  · rintro ⟨hodd, u, -, heven, hs⟩
    unfold hubStep at hs
    rw [if_pos heven] at hs
    omega

end RNS.CollatzHub

/-! ## Free steps of the staircase -/

namespace RNS.CollatzHub

theorem free_step_holds : free_step := by
  unfold free_step
  intro j
  refine ⟨?_, ?_⟩
  · show hubIter 0 (hubStep (hubStep (hubStep (16 * j + 5)))) = 27 * j + 9
    rw [hubIter_zero]
    unfold hubStep
    split_ifs <;> omega
  · show hubIter 0 (hubStep (hubStep (16 * j + 13))) = 18 * j + 15
    rw [hubIter_zero]
    unfold hubStep
    split_ifs <;> omega

end RNS.CollatzHub


/-! ## Blocks of ones in the row number -/

namespace RNS.CollatzHub

private theorem handoff (A : Nat) (hA : 0 < A) : col^[5] (48 * A - 5) = 54 * A - 5 := by
  have h1 : col (48 * A - 5) = 144 * A - 14 := by unfold col; split_ifs <;> omega
  have h2 : col (144 * A - 14) = 72 * A - 7 := by unfold col; split_ifs <;> omega
  have h3 : col (72 * A - 7) = 216 * A - 20 := by unfold col; split_ifs <;> omega
  have h4 : col (216 * A - 20) = 108 * A - 10 := by unfold col; split_ifs <;> omega
  have h5 : col (108 * A - 10) = 54 * A - 5 := by unfold col; split_ifs <;> omega
  show col (col (col (col (col (48 * A - 5))))) = 54 * A - 5
  rw [h1, h2, h3, h4, h5]

theorem block_handoff_holds : block_handoff := by
  unfold block_handoff
  exact handoff

private theorem chain (t : Nat) : ∀ L m : Nat, 0 < m →
    col^[5 * t] (6 * (2 ^ (3 * t + L) * m) - 5) = 6 * (9 ^ t * (2 ^ L * m)) - 5 := by
  induction t with
  | zero =>
    intro L m _
    simp only [Nat.mul_zero, Nat.zero_add, pow_zero, one_mul, Function.iterate_zero_apply]
  | succ t ih =>
    intro L m hm
    have hA : 0 < 2 ^ (3 * t + L) * m := Nat.mul_pos (pow_pos (by norm_num) _) hm
    have e1 : 6 * (2 ^ (3 * (t + 1) + L) * m) = 48 * (2 ^ (3 * t + L) * m) := by
      rw [show 3 * (t + 1) + L = (3 * t + L) + 3 by ring, pow_add]
      ring
    have e2 : 54 * (2 ^ (3 * t + L) * m) = 6 * (2 ^ (3 * t + L) * (9 * m)) := by ring
    rw [show 5 * (t + 1) = 5 * t + 5 by ring, Function.iterate_add_apply, e1, handoff _ hA, e2,
      ih L (9 * m) (by omega)]
    congr 1
    ring

theorem block_chain_holds : block_chain := by
  unfold block_chain
  intro t
  exact chain t

private theorem tail_two (M : Nat) (hM : M % 2 = 1) :
    col^[6] (24 * M - 5) = (27 * M - 5) / 2 := by
  have h1 : col (24 * M - 5) = 72 * M - 14 := by unfold col; split_ifs <;> omega
  have h2 : col (72 * M - 14) = 36 * M - 7 := by unfold col; split_ifs <;> omega
  have h3 : col (36 * M - 7) = 108 * M - 20 := by unfold col; split_ifs <;> omega
  have h4 : col (108 * M - 20) = 54 * M - 10 := by unfold col; split_ifs <;> omega
  have h5 : col (54 * M - 10) = 27 * M - 5 := by unfold col; split_ifs <;> omega
  have h6 : col (27 * M - 5) = (27 * M - 5) / 2 := by unfold col; split_ifs <;> omega
  show col (col (col (col (col (col (24 * M - 5)))))) = (27 * M - 5) / 2
  rw [h1, h2, h3, h4, h5, h6]

private theorem tail_zero (M : Nat) (hM : M % 2 = 1) :
    col^[3] (6 * M - 5) = (9 * M - 7) / 2 := by
  have h1 : col (6 * M - 5) = 18 * M - 14 := by unfold col; split_ifs <;> omega
  have h2 : col (18 * M - 14) = 9 * M - 7 := by unfold col; split_ifs <;> omega
  have h3 : col (9 * M - 7) = (9 * M - 7) / 2 := by unfold col; split_ifs <;> omega
  show col (col (col (6 * M - 5))) = (9 * M - 7) / 2
  rw [h1, h2, h3]

theorem block_of_ones_drops_holds : block_of_ones_drops := by
  unfold block_of_ones_drops
  intro t m hm
  have h9 : 9 ^ t % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hM : (9 ^ t * m) % 2 = 1 := by
    rw [Nat.mul_mod, h9, hm]
  constructor
  · intro ht
    rw [show 5 * t + 6 = 6 + 5 * t by ring, Function.iterate_add_apply, chain t 2 m (by omega),
      show 6 * (9 ^ t * (2 ^ 2 * m)) = 24 * (9 ^ t * m) by ring, tail_two _ hM]
    obtain rfl | rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    all_goals simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
    all_goals omega
  · intro h1 h2
    have hc := chain t 0 m (by omega)
    simp only [Nat.add_zero, pow_zero, one_mul] at hc
    rw [show 5 * t + 3 = 3 + 5 * t by ring, Function.iterate_add_apply, hc, tail_zero _ hM]
    obtain rfl | rfl : t = 1 ∨ t = 2 := by omega
    all_goals simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
    all_goals omega

end RNS.CollatzHub


/-! ## One-drop mountains -/

namespace RNS.CollatzHub

private theorem two_steps (B : Nat) : col (col (2 * B - 1)) = 3 * B - 1 := by
  have h1 : col (2 * B - 1) = 6 * B - 2 := by unfold col; split_ifs <;> omega
  rw [h1]
  unfold col
  split_ifs <;> omega

private theorem climb (j : Nat) : ∀ a : Nat, col^[2 * j] (2 ^ j * a - 1) = 3 ^ j * a - 1 := by
  induction j with
  | zero => intro a; simp
  | succ j ih =>
    intro a
    have e : col^[2] (2 ^ (j + 1) * a - 1) = 2 ^ j * (3 * a) - 1 := by
      show col (col (2 ^ (j + 1) * a - 1)) = 2 ^ j * (3 * a) - 1
      rw [show 2 ^ (j + 1) * a = 2 * (2 ^ j * a) by ring, two_steps]
      congr 1
      ring
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, Function.iterate_add_apply, e, ih (3 * a)]
    congr 1
    ring

theorem climb_formula_holds : climb_formula := by
  unfold climb_formula
  intro j a
  exact climb j a

private theorem halve (h : Nat) : ∀ c : Nat, col^[h] (2 ^ h * c) = c := by
  induction h with
  | zero => intro c; simp
  | succ h ih =>
    intro c
    have e : col (2 * (2 ^ h * c)) = 2 ^ h * c := by
      generalize 2 ^ h * c = D
      unfold col
      split_ifs <;> omega
    rw [Function.iterate_add_apply, Function.iterate_one,
      show 2 ^ (h + 1) * c = 2 * (2 ^ h * c) by ring, e, ih c]

theorem halving_formula_holds : halving_formula := by
  unfold halving_formula
  intro h c
  exact halve h c

theorem one_drop_tide_holds : one_drop_tide := by
  unfold one_drop_tide
  intro j h m c heq hsize
  have hc : 3 ^ j * m - 1 = 2 ^ h * c := by
    generalize 3 ^ j * m = X at heq ⊢
    generalize 2 ^ h * c = A at heq ⊢
    omega
  constructor
  · rw [show 2 * j + h = h + 2 * j by ring, Function.iterate_add_apply, climb, hc, halve]
  · have e1 : 2 ^ (j + h) * m = 2 ^ h * (2 ^ j * m) := by
      rw [pow_add]
      ring
    have e2 : 2 ^ h * (c + 1) = 2 ^ h * c + 2 ^ h := by ring
    have key : 2 ^ h * (c + 1) < 2 ^ h * (2 ^ j * m) := by
      rw [e1] at hsize
      rw [e2]
      generalize 2 ^ h * (2 ^ j * m) = Bv at hsize ⊢
      generalize 2 ^ h * c = A at heq ⊢
      generalize 3 ^ j * m = X at heq hsize
      generalize 2 ^ h = P at hsize ⊢
      omega
    have hlt : c + 1 < 2 ^ j * m := lt_of_mul_lt_mul_left key (Nat.zero_le _)
    generalize 2 ^ j * m = Q at hlt ⊢
    omega

end RNS.CollatzHub


/-! ## Building a mountain block by block -/

namespace RNS.CollatzHub

private theorem block (j d m c : Nat) (h : 3 ^ j * m = 2 ^ d * c + 1) :
    col^[2 * j + d] (2 ^ j * m - 1) = c := by
  have hc : 3 ^ j * m - 1 = 2 ^ d * c := by
    generalize 3 ^ j * m = X at h ⊢
    generalize 2 ^ d * c = A at h ⊢
    omega
  rw [show 2 * j + d = d + 2 * j by ring, Function.iterate_add_apply, climb, hc, halve]

theorem block_step_holds : block_step := by
  unfold block_step
  intro j d m c h
  exact block j d m c h

private theorem landing (j d j₂ m m₂ : Nat) (hm : 0 < m₂)
    (h : 3 ^ j * m + 2 ^ d = 2 ^ (d + j₂) * m₂ + 1) :
    col^[2 * j + d] (2 ^ j * m - 1) = 2 ^ j₂ * m₂ - 1 := by
  apply block
  have hQ : 0 < 2 ^ j₂ * m₂ := Nat.mul_pos (pow_pos (by norm_num) _) hm
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ j₂ * m₂ = q + 1 :=
    ⟨2 ^ j₂ * m₂ - 1, by generalize 2 ^ j₂ * m₂ = Q at hQ ⊢; omega⟩
  have e : 2 ^ (d + j₂) * m₂ = 2 ^ d * q + 2 ^ d := by
    rw [pow_add, mul_assoc, hq]
    ring
  rw [hq, show q + 1 - 1 = q by omega]
  rw [e] at h
  generalize 3 ^ j * m = X at h ⊢
  generalize 2 ^ d * q = A at h ⊢
  generalize 2 ^ d = P at h ⊢
  omega

theorem block_landing_holds : block_landing := by
  unfold block_landing
  intro j d j₂ m m₂ hm h
  exact landing j d j₂ m m₂ hm h

theorem block_ending_lift_holds : block_ending_lift := by
  unfold block_ending_lift
  intro j D E t m m' m₂ m₂' h h'
  have hcop : Nat.gcd (2 ^ (D + t)) (3 ^ j) = 1 :=
    Nat.coprime_pow_primes (D + t) j Nat.prime_two Nat.prime_three (by norm_num)
  have hD : (2 : Nat) ^ D ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [pow_add]
  constructor
  · intro hm
    have h1 : 3 ^ j * m + E ≡ 3 ^ j * m' + E [MOD 2 ^ D * 2 ^ t] :=
      (hm.mul_left (3 ^ j)).add_right E
    rw [h, h'] at h1
    exact Nat.ModEq.mul_left_cancel' hD h1
  · intro hm
    have h1 : 2 ^ D * m₂ ≡ 2 ^ D * m₂' [MOD 2 ^ D * 2 ^ t] := hm.mul_left' (2 ^ D)
    rw [← h, ← h'] at h1
    have h2 : 3 ^ j * m ≡ 3 ^ j * m' [MOD 2 ^ D * 2 ^ t] := Nat.ModEq.add_right_cancel' E h1
    rw [← pow_add] at h2 ⊢
    exact Nat.ModEq.cancel_left_of_coprime hcop h2

theorem two_blocks_holds : two_blocks := by
  unfold two_blocks
  intro j d j₂ d₂ m m₂ c hm h1 h2
  rw [Function.iterate_add_apply, landing j d j₂ m m₂ hm h1]
  exact block j₂ d₂ m₂ c h2

end RNS.CollatzHub


/-! ## The cycle equation -/

namespace RNS.CollatzHub

private theorem landing_shape (n : Nat) : ∀ x : Nat,
    2 ^ halvingCount (parityWord x n) * col^[n] x =
      3 ^ oddCount (parityWord x n) * x + shapeOffset (parityWord x n) := by
  induction n with
  | zero => intro x; simp [parityWord, halvingCount, oddCount, shapeOffset]
  | succ n ih =>
    intro x
    have ih' := ih (col x)
    rw [Function.iterate_add_apply, Function.iterate_one]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have hc : col x = x / 2 := by unfold col; simp [h]
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
      have hy : 2 * y / 2 = y := by omega
      simp only [parityWord, h, show ((0 : Nat) == 1) = false from rfl, halvingCount,
        oddCount, shapeOffset]
      rw [hc, hy] at ih' ⊢
      rw [pow_succ]
      calc 2 ^ halvingCount (parityWord y n) * 2 * col^[n] y
          = 2 * (2 ^ halvingCount (parityWord y n) * col^[n] y) := by ring
        _ = 2 * (3 ^ oddCount (parityWord y n) * y + shapeOffset (parityWord y n)) := by
            rw [ih']
        _ = 3 ^ oddCount (parityWord y n) * (2 * y) + 2 * shapeOffset (parityWord y n) := by
            ring
    · have hc : col x = 3 * x + 1 := by unfold col; simp [h]
      simp only [parityWord, h, show ((1 : Nat) == 1) = true from rfl, halvingCount,
        oddCount, shapeOffset]
      rw [hc] at ih' ⊢
      rw [ih']
      ring

theorem shape_landing_holds : shape_landing := by
  unfold shape_landing
  intro n x
  exact landing_shape n x

theorem cycle_equation_holds : cycle_equation := by
  unfold cycle_equation
  intro n x hx
  have h := landing_shape n x
  rw [hx] at h
  rw [Nat.sub_mul]
  generalize 2 ^ halvingCount (parityWord x n) * x = P at h ⊢
  generalize 3 ^ oddCount (parityWord x n) * x = Q at h ⊢
  omega

theorem cycle_shape_tests_holds : cycle_shape_tests := by
  unfold cycle_shape_tests
  refine ⟨by decide, by decide, ?_⟩
  intro x hw hx
  have h := landing_shape 6 x
  rw [hx, hw] at h
  simp only [halvingCount, oddCount, shapeOffset, Nat.reducePow, Nat.reduceMul,
    Nat.reduceAdd] at h
  omega

end RNS.CollatzHub


/-! ## Shadows of the negative cycles -/

namespace RNS.CollatzHub

private theorem iter6 (f : Nat → Nat) (x : Nat) : f^[6] x = f (f (f (f (f (f x))))) := rfl

private theorem neg17_once (y : Nat) (hy : 0 < y) : col^[18] (2048 * y - 17) = 2187 * y - 17 := by
  have h1 : col (2048 * y - 17) = 6144 * y - 50 := by unfold col; split_ifs <;> omega
  have h2 : col (6144 * y - 50) = 3072 * y - 25 := by unfold col; split_ifs <;> omega
  have h3 : col (3072 * y - 25) = 9216 * y - 74 := by unfold col; split_ifs <;> omega
  have h4 : col (9216 * y - 74) = 4608 * y - 37 := by unfold col; split_ifs <;> omega
  have h5 : col (4608 * y - 37) = 13824 * y - 110 := by unfold col; split_ifs <;> omega
  have h6 : col (13824 * y - 110) = 6912 * y - 55 := by unfold col; split_ifs <;> omega
  have h7 : col (6912 * y - 55) = 20736 * y - 164 := by unfold col; split_ifs <;> omega
  have h8 : col (20736 * y - 164) = 10368 * y - 82 := by unfold col; split_ifs <;> omega
  have h9 : col (10368 * y - 82) = 5184 * y - 41 := by unfold col; split_ifs <;> omega
  have h10 : col (5184 * y - 41) = 15552 * y - 122 := by unfold col; split_ifs <;> omega
  have h11 : col (15552 * y - 122) = 7776 * y - 61 := by unfold col; split_ifs <;> omega
  have h12 : col (7776 * y - 61) = 23328 * y - 182 := by unfold col; split_ifs <;> omega
  have h13 : col (23328 * y - 182) = 11664 * y - 91 := by unfold col; split_ifs <;> omega
  have h14 : col (11664 * y - 91) = 34992 * y - 272 := by unfold col; split_ifs <;> omega
  have h15 : col (34992 * y - 272) = 17496 * y - 136 := by unfold col; split_ifs <;> omega
  have h16 : col (17496 * y - 136) = 8748 * y - 68 := by unfold col; split_ifs <;> omega
  have h17 : col (8748 * y - 68) = 4374 * y - 34 := by unfold col; split_ifs <;> omega
  have h18 : col (4374 * y - 34) = 2187 * y - 17 := by unfold col; split_ifs <;> omega
  have A : col^[6] (2048 * y - 17) = 6912 * y - 55 := by
    rw [iter6, h1, h2, h3, h4, h5, h6]
  have Bv : col^[6] (6912 * y - 55) = 23328 * y - 182 := by
    rw [iter6, h7, h8, h9, h10, h11, h12]
  have C : col^[6] (23328 * y - 182) = 2187 * y - 17 := by
    rw [iter6, h13, h14, h15, h16, h17, h18]
  rw [show (18 : Nat) = 6 + (6 + 6) from rfl, Function.iterate_add_apply,
    Function.iterate_add_apply, A, Bv, C]

theorem neg17_handoff_holds : neg17_handoff := by
  unfold neg17_handoff
  exact neg17_once

private theorem neg17_iter (t : Nat) : ∀ y : Nat, 0 < y →
    col^[18 * t] (2048 ^ t * y - 17) = 2187 ^ t * y - 17 := by
  induction t with
  | zero => intro y _; simp
  | succ t ih =>
    intro y hy
    have hA : 0 < 2048 ^ t * y := Nat.mul_pos (pow_pos (by norm_num) _) hy
    rw [show 18 * (t + 1) = 18 * t + 18 by ring, Function.iterate_add_apply,
      show 2048 ^ (t + 1) * y = 2048 * (2048 ^ t * y) by ring, neg17_once _ hA,
      show 2187 * (2048 ^ t * y) = 2048 ^ t * (2187 * y) by ring, ih (2187 * y) (by omega)]
    congr 1
    ring

theorem neg17_chain_holds : neg17_chain := by
  unfold neg17_chain
  exact neg17_iter

end RNS.CollatzHub


/-! ## The digit carry law -/

namespace RNS.CollatzHub

private theorem carry (n : Nat) : ∀ r q : Nat,
    col^[n] (r + 2 ^ (halvingCount (parityWord r n) + 1) * q) =
      col^[n] r + 2 * 3 ^ oddCount (parityWord r n) * q := by
  induction n with
  | zero => intro r q; simp [parityWord, halvingCount, oddCount]
  | succ n ih =>
    intro r q
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have hcr : col r = r / 2 := by unfold col; simp [h]
      have hw : parityWord r (n + 1) = false :: parityWord (r / 2) n := by
        simp [parityWord, h, hcr]
      rw [hw]
      simp only [halvingCount, oddCount]
      have hcx : col (r + 2 ^ (halvingCount (parityWord (r / 2) n) + 1 + 1) * q) =
          r / 2 + 2 ^ (halvingCount (parityWord (r / 2) n) + 1) * q := by
        rw [show 2 ^ (halvingCount (parityWord (r / 2) n) + 1 + 1) * q =
          2 * (2 ^ (halvingCount (parityWord (r / 2) n) + 1) * q) by ring]
        generalize 2 ^ (halvingCount (parityWord (r / 2) n) + 1) * q = Q
        unfold col
        split_ifs <;> omega
      simp only [Function.iterate_add_apply, Function.iterate_one]
      rw [hcx, hcr, ih (r / 2) q]
    · have hcr : col r = 3 * r + 1 := by unfold col; simp [h]
      have hw : parityWord r (n + 1) = true :: parityWord (3 * r + 1) n := by
        simp [parityWord, h, hcr]
      rw [hw]
      simp only [halvingCount, oddCount]
      have hcx : col (r + 2 ^ (halvingCount (parityWord (3 * r + 1) n) + 1) * q) =
          3 * r + 1 + 2 ^ (halvingCount (parityWord (3 * r + 1) n) + 1) * (3 * q) := by
        rw [show 2 ^ (halvingCount (parityWord (3 * r + 1) n) + 1) * q =
            2 * (2 ^ halvingCount (parityWord (3 * r + 1) n) * q) by ring,
          show 2 ^ (halvingCount (parityWord (3 * r + 1) n) + 1) * (3 * q) =
            2 * (3 * (2 ^ halvingCount (parityWord (3 * r + 1) n) * q)) by ring]
        generalize 2 ^ halvingCount (parityWord (3 * r + 1) n) * q = Q
        unfold col
        split_ifs <;> omega
      simp only [Function.iterate_add_apply, Function.iterate_one]
      rw [hcx, hcr, ih (3 * r + 1) (3 * q)]
      ring

theorem digit_carry_holds : digit_carry := by
  unfold digit_carry
  intro n r q
  exact carry n r q

end RNS.CollatzHub


/-! ## The base-3 law -/

namespace RNS.CollatzHub

theorem base3_law_holds : base3_law := by
  unfold base3_law
  intro n x
  rw [landing_shape n x, add_comm, Nat.add_mul_mod_self_left]

end RNS.CollatzHub


/-! ## Catching up: peak signature, short descents, merges, base 6 -/

namespace RNS.CollatzHub

theorem peak_signature_holds : peak_signature := by
  unfold peak_signature
  intro j m hm
  refine ⟨⟨2 * m, by ring⟩, ?_⟩
  intro h
  have h' : 3 ^ j * 3 ∣ 3 ^ j * (2 * m) := by
    rw [show 3 ^ j * 3 = 3 ^ (j + 1) by rw [pow_succ],
      show 3 ^ j * (2 * m) = 2 * 3 ^ j * m by ring]
    exact h
  have h3 : 3 ∣ 2 * m := (mul_dvd_mul_iff_left (pow_ne_zero j (by norm_num : (3 : Nat) ≠ 0))).mp h'
  omega

theorem short_descents_holds : short_descents := by
  unfold short_descents
  intro a
  refine ⟨?_, ?_, ?_⟩
  · have h1 : col (16 * a + 3) = 48 * a + 10 := by unfold col; split_ifs <;> omega
    have h2 : col (48 * a + 10) = 24 * a + 5 := by unfold col; split_ifs <;> omega
    have h3 : col (24 * a + 5) = 72 * a + 16 := by unfold col; split_ifs <;> omega
    have h4 : col (72 * a + 16) = 36 * a + 8 := by unfold col; split_ifs <;> omega
    have h5 : col (36 * a + 8) = 18 * a + 4 := by unfold col; split_ifs <;> omega
    have h6 : col (18 * a + 4) = 9 * a + 2 := by unfold col; split_ifs <;> omega
    show col (col (col (col (col (col (16 * a + 3)))))) = 9 * a + 2
    rw [h1, h2, h3, h4, h5, h6]
  · have h1 : col (32 * a + 11) = 96 * a + 34 := by unfold col; split_ifs <;> omega
    have h2 : col (96 * a + 34) = 48 * a + 17 := by unfold col; split_ifs <;> omega
    have h3 : col (48 * a + 17) = 144 * a + 52 := by unfold col; split_ifs <;> omega
    have h4 : col (144 * a + 52) = 72 * a + 26 := by unfold col; split_ifs <;> omega
    have h5 : col (72 * a + 26) = 36 * a + 13 := by unfold col; split_ifs <;> omega
    have h6 : col (36 * a + 13) = 108 * a + 40 := by unfold col; split_ifs <;> omega
    have h7 : col (108 * a + 40) = 54 * a + 20 := by unfold col; split_ifs <;> omega
    have h8 : col (54 * a + 20) = 27 * a + 10 := by unfold col; split_ifs <;> omega
    rw [show (8 : Nat) = 2 + 6 from rfl, Function.iterate_add_apply, iter6, h1, h2, h3, h4,
      h5, h6]
    show col (col (108 * a + 40)) = 27 * a + 10
    rw [h7, h8]
  · have h1 : col (32 * a + 23) = 96 * a + 70 := by unfold col; split_ifs <;> omega
    have h2 : col (96 * a + 70) = 48 * a + 35 := by unfold col; split_ifs <;> omega
    have h3 : col (48 * a + 35) = 144 * a + 106 := by unfold col; split_ifs <;> omega
    have h4 : col (144 * a + 106) = 72 * a + 53 := by unfold col; split_ifs <;> omega
    have h5 : col (72 * a + 53) = 216 * a + 160 := by unfold col; split_ifs <;> omega
    have h6 : col (216 * a + 160) = 108 * a + 80 := by unfold col; split_ifs <;> omega
    have h7 : col (108 * a + 80) = 54 * a + 40 := by unfold col; split_ifs <;> omega
    have h8 : col (54 * a + 40) = 27 * a + 20 := by unfold col; split_ifs <;> omega
    rw [show (8 : Nat) = 2 + 6 from rfl, Function.iterate_add_apply, iter6, h1, h2, h3, h4,
      h5, h6]
    show col (col (108 * a + 80)) = 27 * a + 20
    rw [h7, h8]

theorem climbs_never_merge_holds : climbs_never_merge := by
  unfold climbs_never_merge
  intro a b h hab
  unfold col at h ⊢
  split_ifs at h ⊢ <;> omega

theorem drop_onto_holds : drop_onto := by
  unfold drop_onto
  intro q v h hq hodd
  have hc : col q = 3 * q + 1 := by unfold col; simp [hodd]
  rw [Function.iterate_add_apply, Function.iterate_one, hc, hq, halve]

theorem shadow_length_holds : shadow_length := by
  unfold shadow_length
  intro x a K y h hy
  rw [h]
  exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)

theorem base6_steps_holds : base6_steps := by
  unfold base6_steps
  intro x
  constructor <;> intro h <;> omega

theorem hub_base6_holds : hub_base6 := by
  unfold hub_base6
  intro n
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold hubStep <;> split_ifs <;> omega

theorem n_register_holds : n_register := by
  unfold n_register
  intro n hn
  refine ⟨?_, ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩ <;> unfold col <;> split_ifs <;> omega

end RNS.CollatzHub


/-! ## The one-digit step and the fork rules -/

namespace RNS.CollatzHub

private theorem syr_even (x : Nat) (h : x % 2 = 0) : syr x = x / 2 := by
  unfold syr; simp [h]

private theorem syr_odd (x : Nat) (h : x % 2 = 1) : syr x = (3 * x + 1) / 2 := by
  unfold syr; simp [h]

private theorem tcarry (n : Nat) : ∀ r q : Nat,
    syr^[n] (r + 2 ^ n * q) = syr^[n] r + 3 ^ tOdd r n * q := by
  induction n with
  | zero => intro r q; simp [tOdd]
  | succ n ih =>
    intro r q
    rw [Function.iterate_add_apply, Function.iterate_one, Function.iterate_add_apply,
      Function.iterate_one]
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have hx : (r + 2 ^ (n + 1) * q) % 2 = 0 := by
        rw [show 2 ^ (n + 1) * q = 2 * (2 ^ n * q) by ring]; omega
      have e : syr (r + 2 ^ (n + 1) * q) = syr r + 2 ^ n * q := by
        rw [syr_even _ hx, syr_even _ h, show 2 ^ (n + 1) * q = 2 * (2 ^ n * q) by ring]
        omega
      rw [e, ih (syr r) q]
      simp [tOdd, h]
    · have hx : (r + 2 ^ (n + 1) * q) % 2 = 1 := by
        rw [show 2 ^ (n + 1) * q = 2 * (2 ^ n * q) by ring]; omega
      have e : syr (r + 2 ^ (n + 1) * q) = syr r + 2 ^ n * (3 * q) := by
        rw [syr_odd _ hx, syr_odd _ h, show 2 ^ (n + 1) * q = 2 * (2 ^ n * q) by ring,
          show 2 ^ n * (3 * q) = 3 * (2 ^ n * q) by ring]
        omega
      rw [e, ih (syr r) (3 * q)]
      simp only [tOdd, h, if_true]
      ring

theorem syr_carry_holds : syr_carry := by
  unfold syr_carry
  intro n r q
  exact tcarry n r q

private theorem decides (i : Nat) : ∀ r k q : Nat, i ≤ k → tOdd (r + 2 ^ k * q) i = tOdd r i := by
  induction i with
  | zero => intro r k q _; simp [tOdd]
  | succ i ih =>
    intro r k q hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have hx : (r + 2 ^ (k' + 1) * q) % 2 = 0 := by
        rw [show 2 ^ (k' + 1) * q = 2 * (2 ^ k' * q) by ring]; omega
      have e : syr (r + 2 ^ (k' + 1) * q) = syr r + 2 ^ k' * q := by
        rw [syr_even _ hx, syr_even _ h, show 2 ^ (k' + 1) * q = 2 * (2 ^ k' * q) by ring]
        omega
      simp only [tOdd, hx, h, e]
      rw [ih (syr r) k' q (by omega)]
    · have hx : (r + 2 ^ (k' + 1) * q) % 2 = 1 := by
        rw [show 2 ^ (k' + 1) * q = 2 * (2 ^ k' * q) by ring]; omega
      have e : syr (r + 2 ^ (k' + 1) * q) = syr r + 2 ^ k' * (3 * q) := by
        rw [syr_odd _ hx, syr_odd _ h, show 2 ^ (k' + 1) * q = 2 * (2 ^ k' * q) by ring,
          show 2 ^ k' * (3 * q) = 3 * (2 ^ k' * q) by ring]
        omega
      simp only [tOdd, hx, h, e]
      rw [ih (syr r) k' (3 * q) (by omega)]

theorem ending_decides_holds : ending_decides := by
  unfold ending_decides
  intro i r k q hk
  exact decides i r k q hk

theorem fork_rules_holds : fork_rules := by
  unfold fork_rules
  refine ⟨?_, ?_⟩
  · intro n r
    have h := tcarry n r 1
    rw [mul_one] at h
    rw [h]
    have hodd : 3 ^ tOdd r n % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    omega
  · intro n u h
    rw [pow_succ, pow_succ]
    omega

end RNS.CollatzHub


/-! ## A certificate for Terras's conjecture -/

namespace RNS.CollatzHub

private theorem tOdd_succ (x n : Nat) :
    tOdd x (n + 1) = (if x % 2 = 1 then 1 else 0) + tOdd (syr x) n := rfl

private theorem syrOffset_succ (x n : Nat) : syrOffset x (n + 1) =
    (if x % 2 = 1 then 3 ^ tOdd (syr x) n else 0) + 2 * syrOffset (syr x) n := rfl

private theorem syr_land (n : Nat) : ∀ x : Nat,
    2 ^ n * syr^[n] x = 3 ^ tOdd x n * x + syrOffset x n := by
  induction n with
  | zero => intro x; simp [tOdd, syrOffset]
  | succ n ih =>
    intro x
    have ih' := ih (syr x)
    rw [Function.iterate_add_apply, Function.iterate_one]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have hne : ¬ x % 2 = 1 := by omega
      rw [tOdd_succ, syrOffset_succ, if_neg hne, if_neg hne, Nat.zero_add, Nat.zero_add,
        pow_succ]
      have hs : syr x = x / 2 := syr_even x h
      have h2 : x = 2 * (x / 2) := by omega
      rw [hs] at ih' ⊢
      calc 2 ^ n * 2 * syr^[n] (x / 2) = 2 * (2 ^ n * syr^[n] (x / 2)) := by ring
        _ = 2 * (3 ^ tOdd (x / 2) n * (x / 2) + syrOffset (x / 2) n) := by rw [ih']
        _ = 3 ^ tOdd (x / 2) n * (2 * (x / 2)) + 2 * syrOffset (x / 2) n := by ring
        _ = 3 ^ tOdd (x / 2) n * x + 2 * syrOffset (x / 2) n := by rw [← h2]
    · rw [tOdd_succ, syrOffset_succ, if_pos h, if_pos h, pow_succ]
      have hs : 2 * syr x = 3 * x + 1 := by rw [syr_odd x h]; omega
      calc 2 ^ n * 2 * syr^[n] (syr x) = 2 * (2 ^ n * syr^[n] (syr x)) := by ring
        _ = 2 * (3 ^ tOdd (syr x) n * syr x + syrOffset (syr x) n) := by rw [ih']
        _ = 3 ^ tOdd (syr x) n * (2 * syr x) + 2 * syrOffset (syr x) n := by ring
        _ = 3 ^ (1 + tOdd (syr x) n) * x + (3 ^ tOdd (syr x) n + 2 * syrOffset (syr x) n) := by
            rw [hs]; ring

theorem syr_landing_holds : syr_landing := by
  unfold syr_landing
  intro n x
  exact syr_land n x

private theorem third (n : Nat) : ∀ x A B : Nat, (∀ i, i < n → 2 ^ (B + i) ≤ 3 ^ (A + tOdd x i)) →
    3 * 2 ^ B * syrOffset x n ≤ tOdd x n * 3 ^ (A + tOdd x n) := by
  induction n with
  | zero => intro x A B _; simp [syrOffset]
  | succ n ih =>
    intro x A B hyp
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have hne : ¬ x % 2 = 1 := by omega
      have hyp' : ∀ i, i < n → 2 ^ (B + 1 + i) ≤ 3 ^ (A + tOdd (syr x) i) := by
        intro i hi
        have hx := hyp (i + 1) (by omega)
        rw [tOdd_succ, if_neg hne, Nat.zero_add, show B + (i + 1) = B + 1 + i by omega] at hx
        exact hx
      have IH := ih (syr x) A (B + 1) hyp'
      rw [tOdd_succ, syrOffset_succ, if_neg hne, if_neg hne, Nat.zero_add, Nat.zero_add]
      calc 3 * 2 ^ B * (2 * syrOffset (syr x) n) = 3 * 2 ^ (B + 1) * syrOffset (syr x) n := by
            rw [pow_succ]; ring
        _ ≤ tOdd (syr x) n * 3 ^ (A + tOdd (syr x) n) := IH
    · have h0 : 2 ^ B ≤ 3 ^ A := by
        have hx := hyp 0 (by omega)
        simpa [tOdd] using hx
      have hyp' : ∀ i, i < n → 2 ^ (B + 1 + i) ≤ 3 ^ (A + 1 + tOdd (syr x) i) := by
        intro i hi
        have hx := hyp (i + 1) (by omega)
        rw [tOdd_succ, if_pos h, show B + (i + 1) = B + 1 + i by omega,
          show A + (1 + tOdd (syr x) i) = A + 1 + tOdd (syr x) i by omega] at hx
        exact hx
      have IH := ih (syr x) (A + 1) (B + 1) hyp'
      have t1 : 3 * 2 ^ B * 3 ^ tOdd (syr x) n ≤ 3 * 3 ^ A * 3 ^ tOdd (syr x) n :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) h0) (le_refl _)
      rw [tOdd_succ, syrOffset_succ, if_pos h, if_pos h]
      calc 3 * 2 ^ B * (3 ^ tOdd (syr x) n + 2 * syrOffset (syr x) n)
          = 3 * 2 ^ B * 3 ^ tOdd (syr x) n + 3 * 2 ^ (B + 1) * syrOffset (syr x) n := by
            rw [pow_succ]; ring
        _ ≤ 3 * 3 ^ A * 3 ^ tOdd (syr x) n +
              tOdd (syr x) n * 3 ^ (A + 1 + tOdd (syr x) n) := Nat.add_le_add t1 IH
        _ = (1 + tOdd (syr x) n) * 3 ^ (A + (1 + tOdd (syr x) n)) := by ring

theorem offset_third_holds : offset_third := by
  unfold offset_third
  intro n x A B hyp
  exact third n x A B hyp

theorem terras_certificate_holds : terras_certificate := by
  unfold terras_certificate
  intro n x hyp hlt hbig
  have hland := syr_land n x
  have hb := third n x 0 0 (by
    intro i hi
    simpa using hyp i hi)
  simp only [Nat.zero_add, pow_zero, mul_one] at hb
  have hsub : x * (2 ^ n - 3 ^ tOdd x n) = x * 2 ^ n - x * 3 ^ tOdd x n := Nat.mul_sub _ _ _
  have hle : x * 3 ^ tOdd x n ≤ x * 2 ^ n := Nat.mul_le_mul (le_refl x) hlt.le
  rw [show 3 * x * (2 ^ n - 3 ^ tOdd x n) = 3 * (x * (2 ^ n - 3 ^ tOdd x n)) by ring, hsub] at hbig
  have key : 2 ^ n * syr^[n] x < 2 ^ n * x := by
    rw [hland, show 2 ^ n * x = x * 2 ^ n by ring, show 3 ^ tOdd x n * x = x * 3 ^ tOdd x n by ring]
    generalize x * 2 ^ n = XP at hbig hle ⊢
    generalize x * 3 ^ tOdd x n = XQ at hbig hle ⊢
    generalize tOdd x n * 3 ^ tOdd x n = M at hbig hb
    generalize syrOffset x n = O at hb ⊢
    omega
  exact lt_of_mul_lt_mul_left key (Nat.zero_le _)

end RNS.CollatzHub


/-! ## Terras's conjecture can only fail on very long trips -/

namespace RNS.CollatzHub

theorem terras_needs_long_trip_holds : terras_needs_long_trip := by
  unfold terras_needs_long_trip
  intro C μ gap n x hyp hlt hx
  apply terras_certificate_holds n x hyp hlt
  have hG : 0 < 2 ^ n - 3 ^ tOdd x n := by omega
  rcases Nat.eq_zero_or_pos (tOdd x n) with hu | hu
  · have hx1 : 0 < x := by
      rw [hu, zero_pow (Nat.succ_ne_zero μ), mul_zero] at hx
      omega
    have h0 : tOdd x n * 3 ^ tOdd x n = 0 := by rw [hu]; simp
    rw [h0]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hx1) hG
  · have hg := gap (tOdd x n) n hu hlt
    have h1 : tOdd x n * 3 ^ tOdd x n ≤
        tOdd x n * (C * tOdd x n ^ μ * (2 ^ n - 3 ^ tOdd x n)) :=
      Nat.mul_le_mul (le_refl _) hg
    have h2 : tOdd x n * (C * tOdd x n ^ μ * (2 ^ n - 3 ^ tOdd x n)) =
        C * tOdd x n ^ (μ + 1) * (2 ^ n - 3 ^ tOdd x n) := by ring
    have h3 : C * tOdd x n ^ (μ + 1) * (2 ^ n - 3 ^ tOdd x n) <
        3 * x * (2 ^ n - 3 ^ tOdd x n) := mul_lt_mul_of_pos_right hx hG
    omega

end RNS.CollatzHub

#print axioms RNS.CollatzHub.hub_step_tracks_collatz_holds
#print axioms RNS.CollatzHub.run_formula_holds
#print axioms RNS.CollatzHub.exit_pairing_holds
#print axioms RNS.CollatzHub.predecessors_complete_holds
#print axioms RNS.CollatzHub.ladder_entry_holds
#print axioms RNS.CollatzHub.ladder_cycle_holds
#print axioms RNS.CollatzHub.run_entry_holds
#print axioms RNS.CollatzHub.pairing_is_ladder_holds
#print axioms RNS.CollatzHub.up_only_on_bad_loop_holds
#print axioms RNS.CollatzHub.funnel_trunk_holds
#print axioms RNS.CollatzHub.fair_block_holds
#print axioms RNS.CollatzHub.counting_step_holds
#print axioms RNS.CollatzHub.count_zero_at_ceiling_holds
#print axioms RNS.CollatzHub.rung_hub_value_holds
#print axioms RNS.CollatzHub.ladder_sum_holds
#print axioms RNS.CollatzHub.sub_peak_rule_holds
#print axioms RNS.CollatzHub.free_step_holds
#print axioms RNS.CollatzHub.block_handoff_holds
#print axioms RNS.CollatzHub.block_chain_holds
#print axioms RNS.CollatzHub.block_of_ones_drops_holds
#print axioms RNS.CollatzHub.climb_formula_holds
#print axioms RNS.CollatzHub.halving_formula_holds
#print axioms RNS.CollatzHub.one_drop_tide_holds
#print axioms RNS.CollatzHub.block_step_holds
#print axioms RNS.CollatzHub.block_landing_holds
#print axioms RNS.CollatzHub.block_ending_lift_holds
#print axioms RNS.CollatzHub.two_blocks_holds
#print axioms RNS.CollatzHub.shape_landing_holds
#print axioms RNS.CollatzHub.cycle_equation_holds
#print axioms RNS.CollatzHub.cycle_shape_tests_holds
#print axioms RNS.CollatzHub.neg17_handoff_holds
#print axioms RNS.CollatzHub.neg17_chain_holds
#print axioms RNS.CollatzHub.digit_carry_holds
#print axioms RNS.CollatzHub.base3_law_holds
#print axioms RNS.CollatzHub.peak_signature_holds
#print axioms RNS.CollatzHub.short_descents_holds
#print axioms RNS.CollatzHub.climbs_never_merge_holds
#print axioms RNS.CollatzHub.drop_onto_holds
#print axioms RNS.CollatzHub.shadow_length_holds
#print axioms RNS.CollatzHub.base6_steps_holds
#print axioms RNS.CollatzHub.hub_base6_holds
#print axioms RNS.CollatzHub.n_register_holds
#print axioms RNS.CollatzHub.syr_carry_holds
#print axioms RNS.CollatzHub.ending_decides_holds
#print axioms RNS.CollatzHub.fork_rules_holds
#print axioms RNS.CollatzHub.syr_landing_holds
#print axioms RNS.CollatzHub.offset_third_holds
#print axioms RNS.CollatzHub.terras_certificate_holds
#print axioms RNS.CollatzHub.terras_needs_long_trip_holds

/-! ## Joining a climb on the way up (from 2026-11-28, merged 2026-12-06, built clean, standard axioms) -/

namespace RNS.CollatzHub

theorem climb_ladder_dead_holds : climb_ladder_dead := by
  unfold climb_ladder_dead
  intro a k m hk hm
  have h3 : 3 ∣ 2 ^ a * 3 ^ k * m :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) (2 ^ a)) m
  have hpos : 0 < 2 ^ a * 3 ^ k * m :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) hm
  obtain ⟨B, hB⟩ := h3
  rw [hB] at hpos ⊢
  omega

end RNS.CollatzHub

#print axioms RNS.CollatzHub.climb_ladder_dead_holds
