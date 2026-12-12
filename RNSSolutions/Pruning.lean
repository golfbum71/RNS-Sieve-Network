/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.Field.ZMod        -- remainders modulo a prime form a field
import Mathlib.Tactic.Push               -- `push Not`
import RNSNetwork.Nodes.SurvivorCount.Conclusions
import RNSNetwork.Nodes.Pruning.Conclusions

/-!
# Proof for Pruning

Imports claims only. The conclusion is proved as a step from
`SurvivorCount.general_survivor_count`, taken as the hypothesis `h_gen`.

Tactic proofs: `w_ap_offsets_of_dvd` and `w_ap_offsets_of_gt_not_dvd` are
copied from `rns_sieve_6.lean` (Parts D and E). In the main step, the
source's two `ite` rewrites (which its own comment flags as unverified) are
replaced by `simp [hqd]`, which settles the `if` from the case hypothesis.
-/

namespace RNS.Pruning

/-- **Routine.** Everything in the list of active wheels is a prime. -/
private theorem mem_active_primes_is_prime (limit : Nat) (q : Nat)
    (hq : q ∈ active_primes limit) : q.Prime := by
  unfold active_primes at hq
  exact (Finset.mem_filter.mp hq).2

/-- **Step.** When the wheel divides the spacing, every term of the run has remainder 0, so the run
covers exactly one position. -/
private theorem w_ap_offsets_of_dvd (d k p : Nat) (_hp : p.Prime) (hdvd : p ∣ d)
    (hk : 1 ≤ k) : w (ap_offsets d k) p = 1 := by
  unfold w ap_offsets
  rw [Finset.image_image]
  -- Restate: the set of remainders of the terms has one element.
  show ((Finset.range k).image (fun i => i * d % p)).card = 1
  -- Show that set is {0}.
  have himg : (Finset.range k).image (fun i => i * d % p) = {0} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    constructor
    -- Every term is a multiple of the spacing, hence of the wheel.
    · rintro ⟨i, _, rfl⟩
      obtain ⟨c, hc⟩ := hdvd.mul_left i
      rw [hc]
      exact Nat.mul_mod_right p c
    -- And 0 is the first term's remainder.
    · rintro rfl
      exact ⟨0, by omega, by simp⟩
  rw [himg]
  exact Finset.card_singleton 0

/-- **Key.** When the wheel does not divide the spacing and is at least the run length, the terms
land on different positions, so the run covers as many positions as it has terms. -/
private theorem w_ap_offsets_of_gt_not_dvd (d k q : Nat) (hq : q.Prime) (hnd : ¬ q ∣ d)
    (hkq : k ≤ q) : w (ap_offsets d k) q = k := by
  -- The positions of a prime wheel form a field.
  have : Fact q.Prime := ⟨hq⟩
  unfold w ap_offsets
  rw [Finset.image_image]
  -- Restate: the set of remainders has `k` elements.
  show ((Finset.range k).image (fun i => i * d % q)).card = k
  -- It is enough that different term numbers give different remainders.
  have hinj : Set.InjOn (fun i => i * d % q) ↑(Finset.range k) := by
    -- Take term numbers `i` and `j` below `k` with the same remainder.
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    dsimp only at hij
    -- The spacing is not 0 on the wheel.
    have hdne : (d : ZMod q) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff d q).mp h)
    -- So i × spacing and j × spacing are the same position on the wheel;
    have hcast : ((i * d : ℕ) : ZMod q) = ((j * d : ℕ) : ZMod q) := by
      rw [← ZMod.natCast_mod (i * d) q, ← ZMod.natCast_mod (j * d) q, hij]
    push_cast at hcast
    -- cancel the spacing: i and j are the same position;
    have hicast : (i : ZMod q) = (j : ZMod q) := mul_right_cancel₀ hdne hcast
    -- both are below the wheel, so they are equal as whole numbers.
    have hival : (i : ZMod q).val = i := ZMod.val_cast_of_lt (lt_of_lt_of_le hi hkq)
    have hjval : (j : ZMod q).val = j := ZMod.val_cast_of_lt (lt_of_lt_of_le hj hkq)
    rw [hicast, hjval] at hival
    exact hival.symm
  -- So the remainder set has as many elements as there are terms.
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- **Step:** the whole-cycle survivor count implies the exact pruning
count. -/
theorem valid_starting_residues_card_formula_step
    (h_gen : RNS.SurvivorCount.general_survivor_count) :
    valid_starting_residues_card_formula := by
  unfold valid_starting_residues_card_formula
  -- Take the spacing, run length and limit, with every small prime dividing the spacing.
  intro d k L _hd hk hfloor
  -- The survivor count is a product over the wheels of (wheel − covered positions).
  rw [h_gen (ap_offsets d k) L]
  -- Compare the two products wheel by wheel.
  apply Finset.prod_congr rfl
  intro q hq
  -- The wheel is prime.
  have hqp : q.Prime := mem_active_primes_is_prime L q hq
  -- Two cases.
  by_cases hqd : q ∣ d
  -- The wheel divides the spacing: one position covered, so wheel − 1 survive.
  · rw [w_ap_offsets_of_dvd d k q hqp hqd hk]
    simp [hqd]
  -- The wheel does not divide the spacing: then it is bigger than the run length (every prime up to
  -- the length divides the spacing),
  · have hqk : k < q := by
      by_contra hcon
      push Not at hcon
      exact hqd (hfloor q hqp hcon)
    -- so the run covers `k` positions and wheel − k survive.
    rw [w_ap_offsets_of_gt_not_dvd d k q hqp hqd (le_of_lt hqk)]
    simp [hqd]

end RNS.Pruning

#print axioms RNS.Pruning.valid_starting_residues_card_formula_step
