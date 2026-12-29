/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.PatternUpperBound.Conclusions

/-!
# The forms `m` and `m + c`, shared by several proofs

* `pattern_value_zero`, `pattern_value_shift`: the product of the forms is `m`, or `m (m + c)` for
  `c ≠ 0`.
* `blocked_count_zero`, `blocked_count_shift`: a wheel blocks one position of the form `m`; of the
  forms `m` and `m + c` (for `c ≠ 0`) it blocks one when it divides `c` and two otherwise.

Used by BrunTwinCount and GapPairs.
-/

namespace RNS.PatternFacts

open RNS.PatternUpperBound RNS.BadWheels

/-- **Routine.** The single form `m` has value `m`. -/
theorem pattern_value_zero (m : ℕ) : pattern_value {(1, 0)} m = m := by
  simp only [pattern_value, Finset.prod_singleton, one_mul, add_zero]

/-- **Routine.** For `c ≠ 0` the forms `m` and `m + c` have product `m (m + c)`. -/
theorem pattern_value_shift (c m : ℕ) (hc : c ≠ 0) :
    pattern_value {(1, 0), (1, c)} m = m * (m + c) := by
  rw [pattern_value, Finset.prod_pair (fun h => hc (Prod.mk.inj h).2.symm)]
  simp only [one_mul, add_zero]

/-- **Routine.** The form `m` is blocked by a wheel at one position, the residue 0. -/
theorem blocked_count_zero (p : ℕ) (hp : 0 < p) : blocked_count {(1, 0)} p = 1 := by
  unfold blocked_count blocked
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, exists_eq_left, one_mul,
    add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    rwa [Nat.mod_eq_of_lt h1] at h2
  · rintro rfl
    exact ⟨hp, Nat.zero_mod p⟩

/-- **Routine.** For `c ≠ 0` the forms `m` and `m + c` are blocked by a wheel at one position
(the residue 0) when it divides `c`, and at two (0 and minus `c`) otherwise. -/
theorem blocked_count_shift (p c : ℕ) (hp : 0 < p) (hc : c ≠ 0) :
    blocked_count {(1, 0), (1, c)} p = if p ∣ c then 1 else 2 := by
  have hk : c % p < p := Nat.mod_lt _ hp
  -- Below p, the residue of r + c is 0 exactly when r + (c mod p) is 0 or p.
  have key : ∀ r < p, ((r + c) % p = 0 ↔ r + c % p = 0 ∨ r + c % p = p) := by
    intro r hr
    rw [Nat.add_mod, Nat.mod_eq_of_lt hr]
    generalize c % p = k at hk ⊢
    by_cases h : r + k < p
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  unfold blocked_count blocked
  by_cases h0 : c % p = 0
  -- The wheel divides c: only the residue 0.
  · rw [if_pos (Nat.dvd_of_mod_eq_zero h0), Finset.card_eq_one]
    generalize c % p = k at hk key h0
    refine ⟨0, ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, one_mul, add_zero]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · rwa [Nat.mod_eq_of_lt h1] at h2
      · have := (key r h1).mp h2
        omega
    · rintro rfl
      exact ⟨hp, Or.inl (Nat.zero_mod p)⟩
  -- It does not: the residues 0 and p − (c mod p), which differ.
  · rw [if_neg (fun h => h0 (Nat.mod_eq_zero_of_dvd h)), Finset.card_eq_two]
    generalize c % p = k at hk key h0
    refine ⟨0, p - k, by omega, ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, one_mul, add_zero]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · left
        rwa [Nat.mod_eq_of_lt h1] at h2
      · right
        have := (key r h1).mp h2
        omega
    · rintro (rfl | rfl)
      · exact ⟨hp, Or.inl (Nat.zero_mod p)⟩
      · exact ⟨by omega, Or.inr ((key _ (by omega)).mpr (Or.inr (by omega)))⟩

end RNS.PatternFacts
