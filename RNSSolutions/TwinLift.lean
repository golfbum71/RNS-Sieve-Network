/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import RNSNetwork.Nodes.TwinLift.Conclusions

/-!
# Proofs for TwinLift

Imports claims only; this node rests on no other node.

On the new wheel `q` the copies `r + k * M` read `r + k * M` modulo `q`. Since
`M` is not a multiple of `q`, it has an inverse there, so the copy is blocked
for the first number exactly when `k` reads `-r / M`, and for the second
exactly when `k` reads `(-r - 2) / M`. These two readings differ because 2 is
not a multiple of `q`. Counting: two blocked copies out of `q`.
-/

namespace RNS.TwinLift

theorem twin_lift_two_blocked_holds : twin_lift_two_blocked := by
  intro q hq h5 M r hM
  haveI := Fact.mk hq
  have hMz : (M : ZMod q) ≠ 0 := by
    intro h
    exact hM ((ZMod.natCast_eq_zero_iff M q).mp h)
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  have hinv : (M : ZMod q)⁻¹ * (M : ZMod q) = 1 := inv_mul_cancel₀ hMz
  set a : ZMod q := -(r : ZMod q) * (M : ZMod q)⁻¹ with ha
  set b : ZMod q := (-(r : ZMod q) - 2) * (M : ZMod q)⁻¹ with hb
  -- a reading `k` below `q` is the number `k` itself
  have hval : ∀ k : Nat, k < q → ∀ c : ZMod q, (k = c.val ↔ (k : ZMod q) = c) := by
    intro k hk c
    constructor
    · intro h
      rw [h, ZMod.natCast_zmod_val]
    · intro h
      rw [← h, ZMod.val_cast_of_lt hk]
  have key1 : ∀ k : Nat, k < q → (q ∣ r + k * M ↔ k = a.val) := by
    intro k hk
    rw [hval k hk, ← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h
      have h' : (k : ZMod q) * M = -r := by linear_combination h
      calc (k : ZMod q) = (k : ZMod q) * M * (M : ZMod q)⁻¹ := by
              rw [mul_assoc, mul_comm (M : ZMod q) _, hinv, mul_one]
        _ = a := by rw [h', ha]
    · intro h
      rw [h, ha, mul_assoc, hinv]
      ring
  have key2 : ∀ k : Nat, k < q → (q ∣ r + k * M + 2 ↔ k = b.val) := by
    intro k hk
    rw [hval k hk, ← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h
      have h' : (k : ZMod q) * M = -r - 2 := by linear_combination h
      calc (k : ZMod q) = (k : ZMod q) * M * (M : ZMod q)⁻¹ := by
              rw [mul_assoc, mul_comm (M : ZMod q) _, hinv, mul_one]
        _ = b := by rw [h', hb]
    · intro h
      rw [h, hb, mul_assoc, hinv]
      ring
  have hab : a.val ≠ b.val := by
    intro h
    have hab' : a = b := ZMod.val_injective q h
    have : (-(r : ZMod q)) = -(r : ZMod q) - 2 := by
      have := congrArg (· * (M : ZMod q)) hab'
      simp only [ha, hb, mul_assoc, hinv, mul_one] at this
      exact this
    apply h2
    linear_combination this
  refine ⟨a.val, b.val, ZMod.val_lt a, ZMod.val_lt b, hab, ?_⟩
  intro k hk
  rw [key1 k hk, key2 k hk]

theorem twin_lift_count_holds : twin_lift_count := by
  intro q hq h5 M r hM
  obtain ⟨k₀, k₁, h0, h1, hne, hiff⟩ := twin_lift_two_blocked_holds q hq h5 M r hM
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
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.range q)
    (fun k => q ∣ r + k * M ∨ q ∣ r + k * M + 2)
  rw [hbad, Finset.card_pair hne, Finset.card_range] at hcard
  have hgood : ((Finset.range q).filter
      (fun k => ¬ q ∣ r + k * M ∧ ¬ q ∣ r + k * M + 2)) =
      ((Finset.range q).filter
      (fun k => ¬ (q ∣ r + k * M ∨ q ∣ r + k * M + 2))) := by
    apply Finset.filter_congr
    intro k _
    exact not_or.symm
  rw [hgood]
  omega

end RNS.TwinLift

#print axioms RNS.TwinLift.twin_lift_two_blocked_holds
#print axioms RNS.TwinLift.twin_lift_count_holds
