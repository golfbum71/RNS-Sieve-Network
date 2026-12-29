/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Tactic.NormNum.Prime      -- `norm_num` proving small numbers prime
import RNSNetwork.Nodes.LinearForms.Conclusions

/-!
# Proofs for LinearForms

Rests on no other node. Tactic proofs are copied from
`rns_sieve_6_parts_J_K.lean`, Part K (reported clean by `#print axioms`).
`sophie_germain` is now the shared Vocabulary definition, with the same
meaning as the source's.
-/

namespace RNS.LinearForms

/-- **Routine.** Both forms have a positive leading coefficient (1 and 2); Lean checks it directly. -/
private theorem sophieGermainSystem_pos : ∀ ℓ ∈ sophieGermainSystem, 0 < ℓ.1 := by
  decide

/-- **Routine.** "Both forms are prime at `n`" is the same as "`n` is a Sophie Germain prime". -/
private theorem mem_sophieGermain_iff (n : Nat) :
    (∀ ℓ ∈ sophieGermainSystem, (ℓ.1 * n + ℓ.2).Prime) ↔ sophie_germain n := by
  -- The two forms are `n` and `2n + 1`.
  unfold sophieGermainSystem sophie_germain
  simp only [Finset.mem_insert, Finset.mem_singleton]
  -- Two directions.
  constructor
  · intro h
    -- If both forms are prime, `n` and `2n + 1` are prime.
    exact ⟨by simpa using h (1, 0) (Or.inl rfl),
           by simpa using h (2, 1) (Or.inr rfl)⟩
  -- Conversely, if `n` and `2n + 1` are prime, both forms are.
  · rintro ⟨h1, h2⟩ ℓ (rfl | rfl)
    · simpa using h1
    · simpa using h2

/-- The claim `sophieGermainSystem_admissible`: every prime wheel has a position where neither form
is a multiple of it. -/
theorem sophieGermainSystem_admissible_holds : sophieGermainSystem_admissible := by
  unfold sophieGermainSystem_admissible is_admissible_lin
  -- Take a prime wheel.
  intro p hp
  -- The wheel of size 3 is special.
  by_cases h3 : p = 3
  -- On the wheel of 3, use the position 2:
  · subst h3
    refine ⟨2, by norm_num, ?_⟩
    -- check each form:
    intro ℓ hℓ
    simp only [sophieGermainSystem, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl
    -- 2 is not a multiple of 3,
    · simp only [form_blocked_at]
      norm_num
    -- and 2 × 2 + 1 = 5 is not a multiple of 3.
    · simp only [form_blocked_at]
      norm_num
  -- On any other prime wheel, use the position 1:
  · refine ⟨1, hp.one_lt, ?_⟩
    intro ℓ hℓ
    -- the wheel does not divide 3 (it is a prime other than 3),
    simp only [sophieGermainSystem, Finset.mem_insert, Finset.mem_singleton] at hℓ
    have hp3 : ¬ p ∣ 3 :=
      fun hdvd => h3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd)
    -- check each form:
    rcases hℓ with rfl | rfl
    -- 1 is not a multiple of a prime (primes are at least 2),
    · simp only [form_blocked_at, Nat.mul_one, Nat.add_zero]
      have hp2 := hp.two_le
      have h1p : 1 < p := by omega
      rw [Nat.mod_eq_of_lt h1p]
      decide
    -- and 2 × 1 + 1 = 3 is not a multiple of the wheel.
    · simp only [form_blocked_at]
      intro hz
      exact hp3 (Nat.dvd_of_mod_eq_zero (by simpa using hz))

/-- The claim `sophie_germain_conjecture_of_dickson_conjecture`. -/
theorem sophie_germain_conjecture_of_dickson_conjecture_holds :
    sophie_germain_conjecture_of_dickson_conjecture := by
  unfold sophie_germain_conjecture_of_dickson_conjecture
  -- Assume Dickson's conjecture.
  intro hLF
  -- The Sophie Germain pair is admissible (claim above).
  have hadm : is_admissible_lin sophieGermainSystem := by
    have h := sophieGermainSystem_admissible_holds
    unfold sophieGermainSystem_admissible at h
    exact h
  -- So Dickson gives infinitely many positions where both forms are prime.
  have h := hLF sophieGermainSystem sophieGermainSystem_pos hadm
  -- Those positions are exactly the Sophie Germain primes.
  have heq : {n : Nat | ∀ ℓ ∈ sophieGermainSystem, (ℓ.1 * n + ℓ.2).Prime}
      = {n : Nat | sophie_germain n} := by
    ext n; exact mem_sophieGermain_iff n
  -- So there are infinitely many Sophie Germain primes.
  unfold sophie_germain_conjecture
  rwa [heq] at h

end RNS.LinearForms

#print axioms RNS.LinearForms.sophieGermainSystem_admissible_holds
#print axioms RNS.LinearForms.sophie_germain_conjecture_of_dickson_conjecture_holds
