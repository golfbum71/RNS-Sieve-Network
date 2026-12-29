/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.Order.Interval.Finset.Basic -- `Finset.map_add_right_Icc`
import Mathlib.Tactic.Ring
import RNSNetwork.Nodes.UniformSubdivision.Conclusions
import RNSNetwork.Nodes.BuchstabIdentity.Conclusions
import RNSSolutions.Shared.SurvivorFacts

/-!
# Proofs for UniformSubdivision

Imports claims only, never other nodes' proofs. Proves the node's six claims:
`frozen_wheels_repeat`, `uniform_subdivision`, `uniform_subdivision_plus_side`,
`uniform_subdivision_minus_side`, `column_frozen_repeat` and
`column_one_wheel_removed`.

`uniform_subdivision` is a step from BuchstabIdentity's
`legendre_phi_recurrence` (Meissel's identity for the whole count); the others
are proved directly as `_holds` theorems, the column form of Meissel's identity
through the shared `SurvivorFacts.filter_one_wheel_removed`.
-/

namespace RNS.UniformSubdivision

/-- **Routine.**

Splitting off one period, for any test unchanged by a shift of one
period: the numbers passing it up to one period plus `N` are those in the
first period plus those up to `N`. -/
private theorem card_filter_Icc_add (P : Nat → Prop) [DecidablePred P] (Q N : Nat)
    (hP : ∀ k, P (k + Q) ↔ P k) :
    ((Finset.Icc 1 (Q + N)).filter P).card
      = ((Finset.Icc 1 Q).filter P).card + ((Finset.Icc 1 N).filter P).card := by
  -- 1 to Q + N is 1 to Q, plus 1 to N moved up by Q.
  have hsplit : Finset.Icc 1 (Q + N)
      = Finset.Icc 1 Q ∪ (Finset.Icc 1 N).map (addRightEmbedding Q) := by
    rw [Finset.map_add_right_Icc]
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  -- The two parts do not overlap.
  have hdisj : Disjoint (Finset.Icc 1 Q) ((Finset.Icc 1 N).map (addRightEmbedding Q)) := by
    rw [Finset.map_add_right_Icc, Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    omega
  -- Count each part; the test is unchanged by the shift.
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    Finset.filter_map, Finset.card_map]
  congr 1
  congr 1
  exact Finset.filter_congr (fun k _ => by
    simp only [Function.comp_apply, addRightEmbedding_apply]
    exact hP k)

/-- Splitting off one full cycle: the survivors up to one cycle plus `N` are
the survivors of the first cycle plus the survivors up to `N`. -/
private theorem card_survivors_prod_add (W : Finset Nat) (N : Nat) :
    (survivors_upto W (W.prod id + N)).card
      = (survivors_upto W (W.prod id)).card + (survivors_upto W N).card := by
  unfold survivors_upto
  -- Moving up one cycle does not change survival.
  exact card_filter_Icc_add _ _ _ (fun k => by
    have h := RNS.SurvivorFacts.survives_add_mul_prod W k 1
    rwa [one_mul] at h)

/-- **Frozen wheels repeat**, proved. -/
theorem frozen_wheels_repeat_holds : frozen_wheels_repeat := by
  -- Build up the number of cycles m.
  intro W m r
  -- No cycles: nothing to add.
  induction m with
  | zero => simp
  -- One more cycle: split off one cycle and use the induction.
  | succ m ih =>
    have h : (m + 1) * W.prod id + r = W.prod id + (m * W.prod id + r) := by ring
    rw [h, card_survivors_prod_add, ih]
    ring

end RNS.UniformSubdivision

#print axioms RNS.UniformSubdivision.frozen_wheels_repeat_holds

/-! ## Uniform subdivision -/

namespace RNS.UniformSubdivision

/-- **Routine.**

The arithmetic behind the subdivision. If `M` is `d` times a quotient
plus a remainder below `d`, then `M` times `d + 1`, divided by `d`, rounds
down to `M` plus the quotient, and that, divided by `d + 1`, rounds down to
the quotient. -/
private theorem floor_facts (M d a b : Nat) (hab : d * a + b = M) (hb : b < d) :
    M * (d + 1) / d = M + a ∧ (M + a) / (d + 1) = a := by
  -- Write M = d a + b.
  subst hab
  -- Two divisions to check.
  constructor
  -- M (d + 1) / d = M + a: check it is between the neighbouring multiples of d.
  · apply Nat.div_eq_of_lt_le
    · have e1 : (d * a + b + a) * d = d * (d * a) + b * d + a * d := by ring
      have e2 : (d * a + b) * (d + 1) = d * (d * a) + b * d + a * d + b := by ring
      rw [e1, e2]
      omega
    · have e2 : (d * a + b) * (d + 1) = d * (d * a) + b * d + a * d + b := by ring
      have e3 : (d * a + b + a + 1) * d = d * (d * a) + b * d + a * d + d := by ring
      rw [e2, e3]
      omega
  -- (M + a) / (d + 1) = a: the same kind of check.
  · apply Nat.div_eq_of_lt_le
    · have e4 : a * (d + 1) = d * a + a := by ring
      rw [e4]
      omega
    · have e5 : (a + 1) * (d + 1) = d * a + a + d + 1 := by ring
      rw [e5]
      omega

/-- **Routine.** The end of the `K`-th of the `p - 1` pieces of the new cycle is `K` old cycles plus
the overhang `K M / (p - 1)` (with `M` the old cycle), and dividing that end by `p` gives the
overhang. -/
private theorem piece_end (W : Finset Nat) (p K : Nat) (hp : p.Prime) :
    K * (W.prod id * p) / (p - 1) = K * W.prod id + K * W.prod id / (p - 1) ∧
      (K * W.prod id + K * W.prod id / (p - 1)) / p = K * W.prod id / (p - 1) := by
  have hd : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hp1 : p - 1 + 1 = p := by
    have := hp.two_le
    omega
  obtain ⟨hN, hNp⟩ := floor_facts (K * W.prod id) (p - 1) (K * W.prod id / (p - 1))
    (K * W.prod id % (p - 1)) (Nat.div_add_mod _ _) (Nat.mod_lt _ hd)
  rw [hp1] at hN hNp
  exact ⟨by rw [← hN, Nat.mul_assoc], hNp⟩

/-- **Uniform subdivision**, as a step from BuchstabIdentity's `legendre_phi_recurrence`
(Meissel's identity). -/
theorem uniform_subdivision_step (hL : RNS.BuchstabIdentity.legendre_phi_recurrence) :
    uniform_subdivision := by
  -- Take the wheels, the new prime p and the piece number K.
  intro W p K hp hW hpW
  obtain ⟨hend, hNp⟩ := piece_end W p K hp
  -- Remove p's multiples (Meissel) at the end of the K-th piece, use the floor facts, and repeat
  -- the old cycle K times; the overhang's survivors cancel exactly.
  have hA := hL W p (K * (W.prod id * p) / (p - 1)) hW hp hpW
  rw [hend, hNp, frozen_wheels_repeat_holds W K] at hA
  rw [hend]
  omega

end RNS.UniformSubdivision

#print axioms RNS.UniformSubdivision.uniform_subdivision_step

/-! ## The column forms -/

namespace RNS.UniformSubdivision

/-- **Routine.**

Splitting off one cycle, within one column. With wheels 2 and 3 frozen,
the cycle is a multiple of 6, so a shift by one cycle keeps every number in
its column. -/
private theorem card_col_prod_add (W : Finset Nat) (r N : Nat) (h2 : 2 ∈ W) (h3 : 3 ∈ W) :
    (column_survivors_upto W r (W.prod id + N)).card
      = (column_survivors_upto W r (W.prod id)).card + (column_survivors_upto W r N).card := by
  -- 2 and 3 divide the cycle,
  have h2' : 2 ∣ W.prod id := Finset.dvd_prod_of_mem id h2
  -- so the cycle is a multiple of 6.
  have h3' : 3 ∣ W.prod id := Finset.dvd_prod_of_mem id h3
  unfold column_survivors_upto survivors_upto
  simp only [Finset.filter_filter]
  -- Split off one cycle;
  apply card_filter_Icc_add
  intro k
  -- the column (remainder on 6) and survival are both unchanged by adding the cycle.
  have hmod : (k + W.prod id) % 6 = k % 6 := by omega
  have hs := RNS.SurvivorFacts.survives_add_mul_prod W k 1
  rw [one_mul] at hs
  simp only [hmod, hs]

/-- The claim `column_frozen_repeat`: **frozen wheels repeat, within one column**. -/
theorem column_frozen_repeat_holds : column_frozen_repeat := by
  intro W r K N h2 h3
  -- Build up K.
  induction K with
  -- No cycles: nothing to add.
  | zero => simp
  | succ K ih =>
    -- One more cycle: split it off and use the induction.
    have h : (K + 1) * W.prod id + N = W.prod id + (K * W.prod id + N) := by ring
    rw [h, card_col_prod_add W r _ h2 h3, ih]
    ring

/-- The claim `column_one_wheel_removed`: Meissel's identity with the column test (shared
`SurvivorFacts`). -/
theorem column_one_wheel_removed_holds : column_one_wheel_removed := by
  intro W p N r r' hp hW hpW hr
  exact RNS.SurvivorFacts.filter_one_wheel_removed W p N (fun k => k % 6 = r)
    (fun j => j % 6 = r') hp hW hpW hr

/-- **Routine.**

With wheels 2 and 3 frozen, every survivor leaves remainder 1 or 5 on
division by 6, so any other column is empty. -/
private theorem col_empty (W : Finset Nat) (r N : Nat) (h2 : 2 ∈ W) (h3 : 3 ∈ W)
    (hr : ¬ (r = 1 ∨ r = 5)) : (column_survivors_upto W r N).card = 0 := by
  -- Show there are none.
  rw [Finset.card_eq_zero]
  unfold column_survivors_upto
  rw [Finset.filter_eq_empty_iff]
  -- A survivor k avoids 2 and 3,
  intro k hk hkr
  simp only [survivors_upto, Finset.mem_filter] at hk
  have h2k := hk.2 2 h2
  have h3k := hk.2 3 h3
  -- so its remainder on 6 is 1 or 5, not r.
  omega

/-- **Uniform subdivision, rotating wheel on the 6n+1 side**, proved. -/
theorem uniform_subdivision_plus_side_holds : uniform_subdivision_plus_side := by
  -- Take the wheels (with 2 and 3), the new prime p (one above a multiple of 6), the piece K and
  -- the column r.
  intro W p K r hp hW hpW h2 h3 hp6
  obtain ⟨hend, hNp⟩ := piece_end W p K hp
  -- Multiplying by a prime on the 6n+1 side keeps every column in place.
  have hr : ∀ j, p * j % 6 = r ↔ j % 6 = r := by
    intro j
    rw [Nat.mul_mod, hp6]
    omega
  -- Meissel within the column at the end of the K-th piece,
  have hA := column_one_wheel_removed_holds W p (K * (W.prod id * p) / (p - 1)) r r hp hW hpW hr
  -- simplified with the floor facts and the column repeat.
  rw [hend, hNp, column_frozen_repeat_holds W r K _ h2 h3] at hA
  rw [hend]
  omega

/-- **Uniform subdivision, rotating wheel on the 6n-1 side**, proved. -/
theorem uniform_subdivision_minus_side_holds : uniform_subdivision_minus_side := by
  -- Take the wheels, the new prime p (one below a multiple of 6), the piece K and the column r.
  intro W p K r hp hW hpW h2 h3 hp6
  obtain ⟨hend, hNp⟩ := piece_end W p K hp
  rw [hend]
  -- Two cases on the column.
  by_cases hr15 : r = 1 ∨ r = 5
  · -- Multiplying by a prime on the 6n-1 side swaps the two columns.
    have hr : ∀ j, p * j % 6 = r ↔ j % 6 = 6 - r := by
      intro j
      rw [Nat.mul_mod, hp6]
      omega
    -- Meissel within the column, with the columns swapped,
    have hA := column_one_wheel_removed_holds W p (K * (W.prod id * p) / (p - 1)) r (6 - r)
      hp hW hpW hr
    -- simplified with the floor facts and the column repeat.
    rw [hend, hNp, column_frozen_repeat_holds W r K _ h2 h3] at hA
    omega
  · -- Every other column is empty, so both sides are zero.
    have h6r : ¬ (6 - r = 1 ∨ 6 - r = 5) := by omega
    -- Both sides are counts of empty columns.
    have e1 := col_empty (insert p W) r (K * W.prod id + K * W.prod id / (p - 1))
      (Finset.mem_insert_of_mem h2) (Finset.mem_insert_of_mem h3) hr15
    have e2 := col_empty W (6 - r) (K * W.prod id / (p - 1)) h2 h3 h6r
    have e3 := col_empty W r (W.prod id) h2 h3 hr15
    have e4 := col_empty W r (K * W.prod id / (p - 1)) h2 h3 hr15
    rw [e1, e2, e3, e4, Nat.mul_zero]

end RNS.UniformSubdivision

#print axioms RNS.UniformSubdivision.column_frozen_repeat_holds
#print axioms RNS.UniformSubdivision.column_one_wheel_removed_holds
#print axioms RNS.UniformSubdivision.uniform_subdivision_plus_side_holds
#print axioms RNS.UniformSubdivision.uniform_subdivision_minus_side_holds
