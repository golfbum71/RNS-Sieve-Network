/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import RNSNetwork.Nodes.TwinLift.Conclusions
import RNSNetwork.Nodes.PigeonholeWheel.Conclusions

/-!
# Proofs for TwinLift

Imports claims only. Rests on `PigeonholeWheel.one_closed_copy`: the new
wheel `q`, which does not divide the old cycle `M`, blocks exactly one of the
`q` copies of any position. Applied to the position and to the position plus
2, that gives the two blocked copies; they differ because `q` would otherwise
divide 2. Counting: two blocked copies out of `q`.
-/

namespace RNS.TwinLift

/-- **Routine.** If the copy `i` is the only one of the `q` copies of `s` that the new wheel
blocks, then a copy `k` below `q` is blocked exactly when it is `i`. -/
private theorem blocked_iff_eq {q M s : Nat} {i : Fin q}
    (hi : RNS.PigeonholeWheel.lift_slot q M s i = 0)
    (hu : ∀ j : Fin q, RNS.PigeonholeWheel.lift_slot q M s j = 0 → j = i) (k : Nat) (hk : k < q) :
    q ∣ s + k * M ↔ k = i.val := by
  constructor
  · intro hd
    have h0 : RNS.PigeonholeWheel.lift_slot q M s ⟨k, hk⟩ = 0 := by
      unfold RNS.PigeonholeWheel.lift_slot
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
    exact congrArg Fin.val (hu ⟨k, hk⟩ h0)
  · rintro rfl
    unfold RNS.PigeonholeWheel.lift_slot at hi
    exact (ZMod.natCast_eq_zero_iff _ _).mp hi

/-- The claim `twin_lift_two_blocked`, from `PigeonholeWheel.one_closed_copy`: the new wheel
blocks exactly one copy of the first number and exactly one copy of the second, and these differ
because the new wheel is not 2. -/
theorem twin_lift_two_blocked_step (h : RNS.PigeonholeWheel.one_closed_copy) :
    twin_lift_two_blocked := by
  -- Take the new prime wheel q (not 2), the old cycle M (not a multiple of q) and a position r.
  intro q hq hq2 M r hM
  -- The one copy blocked for r, and the one copy blocked for r + 2.
  obtain ⟨i₀, hi₀, hu₀⟩ := h q M r hq hM
  obtain ⟨i₁, hi₁, hu₁⟩ := h q M (r + 2) hq hM
  -- The copy plus 2 is the copy of r + 2.
  have e : ∀ k : Nat, r + k * M + 2 = r + 2 + k * M := fun k => by ring
  -- The two copies differ: one copy blocked for both would make q divide 2.
  have hne : i₀.val ≠ i₁.val := by
    intro hv
    have h0 := (blocked_iff_eq hi₀ hu₀ i₀.val i₀.isLt).mpr rfl
    have h1 := (blocked_iff_eq hi₁ hu₁ i₀.val i₀.isLt).mpr hv
    rw [← e] at h1
    have h2 : q ∣ 2 := (Nat.dvd_add_right h0).mp h1
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
  refine ⟨i₀.val, i₁.val, i₀.isLt, i₁.isLt, hne, fun k hk => ?_⟩
  rw [blocked_iff_eq hi₀ hu₀ k hk, e k, blocked_iff_eq hi₁ hu₁ k hk]

/-- The claim `twin_lift_count`, from the claim above. -/
theorem twin_lift_count_step (h : twin_lift_two_blocked) : twin_lift_count := by
  intro q hq hq2 M r hM
  -- Take the two blocked copies.
  obtain ⟨k₀, k₁, h0, h1, hne, hiff⟩ := h q hq hq2 M r hM
  -- The blocked copies are exactly {copy a, copy b}.
  have hbad : ((Finset.range q).filter
      (fun k => q ∣ r + k * M ∨ q ∣ r + k * M + 2)) = {k₀, k₁} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hk, h⟩
      exact (hiff k hk).mp h
    · rintro (h | h)
      · rw [h]
        exact ⟨h0, (hiff k₀ h0).mpr (Or.inl rfl)⟩
      · rw [h]
        exact ⟨h1, (hiff k₁ h1).mpr (Or.inr rfl)⟩
  -- Blocked plus open copies = q.
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.range q)
    (fun k => q ∣ r + k * M ∨ q ∣ r + k * M + 2)
  -- There are 2 blocked copies,
  rw [hbad, Finset.card_pair hne, Finset.card_range] at hcard
  -- and "open" means not blocked,
  have hgood : ((Finset.range q).filter
      (fun k => ¬ q ∣ r + k * M ∧ ¬ q ∣ r + k * M + 2)) =
      ((Finset.range q).filter
      (fun k => ¬ (q ∣ r + k * M ∨ q ∣ r + k * M + 2))) := by
    apply Finset.filter_congr
    intro k _
    exact not_or.symm
  rw [hgood]
  -- so q − 2 are open.
  omega

end RNS.TwinLift

#print axioms RNS.TwinLift.twin_lift_two_blocked_step
#print axioms RNS.TwinLift.twin_lift_count_step
