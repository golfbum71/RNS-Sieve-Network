/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Tactic.Ring
import RNSNetwork.Nodes.UniformSubdivision.Conclusions
import RNSNetwork.Nodes.BuchstabIdentity.Conclusions
import RNSNetwork.Nodes.LehmerSplit.Conclusions
import RNSSolutions.Shared.SurvivorFacts

/-!
# Proofs for LehmerSplit

Imports claims only, never other nodes' proofs. Both conclusions are proved
as steps from claims of `UniformSubdivision` (and, for the whole count,
BuchstabIdentity's `legendre_phi_recurrence`), taken as named hypotheses;
`RNSSolutions/Assemble.lean` plugs in the finished proofs.
-/

namespace RNS.LehmerSplit

open RNS.UniformSubdivision

/-- **Routine.**

Nothing survives up to 0, in any column. -/
private theorem column_survivors_upto_zero (W : Finset Nat) (r : Nat) :
    (column_survivors_upto W r 0).card = 0 := by
  rw [Finset.card_eq_zero]
  unfold column_survivors_upto survivors_upto
  rw [Finset.filter_eq_empty_iff]
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  omega

/-- **Lehmer's even split**, as a step from `frozen_wheels_repeat` and BuchstabIdentity's
`legendre_phi_recurrence` (Meissel's identity). -/
theorem lehmer_even_split_step (h_rep : frozen_wheels_repeat)
    (hL : RNS.BuchstabIdentity.legendre_phi_recurrence) : lehmer_even_split := by
  -- Take the wheels, the extra wheel p (remainder 1 on division by k) and the piece number a.
  intro W p k a hp hW hpW hpk
  -- Write p = k t + 1.
  obtain ⟨-, t, hpt⟩ := RNS.SurvivorFacts.eq_mul_add_one_of_mod_eq_one hp.one_lt hpk
  -- Meissel's identity, as a subtraction.
  have h_rem : ∀ N, (survivors_upto (insert p W) N).card
      = (survivors_upto W N).card - (survivors_upto W (N / p)).card := fun N => by
    have := hL W p N hW hp hpW
    omega
  -- Survivors up to the end of the `a`-th interval: the shared count, with Meissel's identity and
  -- the frozen cycle repeating; the overhang's survivors cancel.
  have hcount : (survivors_upto (insert p W) (a * (W.prod id * p) / k)).card
      = a * t * (survivors_upto W (W.prod id)).card := by
    have h := RNS.SurvivorFacts.piece_count (fun N => (survivors_upto (insert p W) N).card)
      (fun N => (survivors_upto W N).card) (fun N => (survivors_upto W N).card) (W.prod id) p k t a
      hp.one_lt hpt (fun N => hL W p N hW hp hpW) (h_rep W)
    dsimp only at h
    omega
  -- Survivors of the whole cycle.
  -- (The whole cycle is p copies of the smaller cycle, minus what p removes.)
  have htotal : (survivors_upto (insert p W) (W.prod id * p)).card
      = k * t * (survivors_upto W (W.prod id)).card := by
    -- The new cycle divided by p is the old cycle.
    have hQp : W.prod id * p / p = W.prod id := Nat.mul_div_cancel _ hp.pos
    -- The old cycle repeated p times holds p times its survivors.
    have hrep := h_rep W p 0
    rw [Nat.add_zero, Nat.mul_comm p (W.prod id), RNS.SurvivorFacts.survivors_upto_zero, Finset.card_empty, Nat.add_zero] at hrep
    -- p × (old count) = k t × (old count) + (old count).
    have hpφ : p * (survivors_upto W (W.prod id)).card
        = k * t * (survivors_upto W (W.prod id)).card + (survivors_upto W (W.prod id)).card := by
      rw [← hpt]
      ring
    -- Removing p keeps (p − 1)/p of them: k t × (old count).
    rw [h_rem _, hQp, hrep]
    omega
  -- So k × (count up to the a-th end) = k × a t × old = a × k t × old = a × (whole count).
  rw [hcount, htotal]
  ring

/-- **Lehmer's even split, within one column**, as a step from
`column_frozen_repeat` and `column_one_wheel_removed`. -/
theorem lehmer_even_split_column_step (h_rep : column_frozen_repeat)
    (h_rem : column_one_wheel_removed) : lehmer_even_split_column := by
  -- Take the wheels, the extra wheel p, the piece number a and the column r.
  intro W p k a r hp hW hpW h2 h3 hpk hp6
  -- Write p = k t + 1.
  obtain ⟨-, t, hpt⟩ := RNS.SurvivorFacts.eq_mul_add_one_of_mod_eq_one hp.one_lt hpk
  -- A wheel on the 6n+1 side keeps every column in place.
  have hr : ∀ j, p * j % 6 = r ↔ j % 6 = r := by
    intro j
    rw [Nat.mul_mod, hp6]
    omega
  -- Count the column's survivors up to the end of the a-th piece: a t copies of the old column
  -- count.
  have hcount : (column_survivors_upto (insert p W) r (a * (W.prod id * p) / k)).card
      = a * t * (column_survivors_upto W r (W.prod id)).card := by
    have h := RNS.SurvivorFacts.piece_count
      (fun N => (column_survivors_upto (insert p W) r N).card)
      (fun N => (column_survivors_upto W r N).card) (fun N => (column_survivors_upto W r N).card)
      (W.prod id) p k t a hp.one_lt hpt (fun N => h_rem W p N r r hp hW hpW hr)
      (fun K N => h_rep W r K N h2 h3)
    dsimp only at h
    omega
  -- Count the column's survivors in the whole cycle: k t copies of the old column count.
  have htotal : (column_survivors_upto (insert p W) r (W.prod id * p)).card
      = k * t * (column_survivors_upto W r (W.prod id)).card := by
    -- The new cycle divided by p is the old cycle.
    have hQp : W.prod id * p / p = W.prod id := Nat.mul_div_cancel _ hp.pos
    -- The old cycle repeated p times, in this column.
    have hrep := h_rep W r p 0 h2 h3
    rw [Nat.add_zero, Nat.mul_comm p (W.prod id), column_survivors_upto_zero, Nat.add_zero]
      at hrep
    -- p × (old count) = k t × (old count) + (old count).
    have hpφ : p * (column_survivors_upto W r (W.prod id)).card
        = k * t * (column_survivors_upto W r (W.prod id)).card
          + (column_survivors_upto W r (W.prod id)).card := by
      rw [← hpt]
      ring
    -- Removing p keeps k t × (old count).
    have hA := h_rem W p (W.prod id * p) r r hp hW hpW hr
    rw [hQp, hrep] at hA
    omega
  -- So k × (count up to the a-th end) = a × (whole count).
  rw [hcount, htotal]
  ring

end RNS.LehmerSplit

#print axioms RNS.LehmerSplit.lehmer_even_split_step
#print axioms RNS.LehmerSplit.lehmer_even_split_column_step
