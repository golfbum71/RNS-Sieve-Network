/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.GermainReciprocals.Conclusions
import RNSNetwork.Nodes.LinearForms.Conclusions  -- `sophieGermainSystem`
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proofs for GermainReciprocals

Imports claims only. `germain_count_le` is a step from
`PatternUpperBound.pattern_count_le` and `BadWheels.blocked_le_card` /
`blocked_eq_card_iff`; `germain_reciprocal_summable` a step from it and
`PatternReciprocals.summable_of_count_bound_rpow` (with the power 2).

The bad factor of the two forms `n` and `2n + 1` is 1: a wheel larger than 2
dividing the bad product would block fewer than two positions
(`BadWheels.blocked_eq_card_iff`), but every odd wheel blocks 0 (where `n` is
divisible) and half of (the wheel − 1) (where `2n + 1` equals the wheel). The
pattern is `LinearForms.sophieGermainSystem`.
-/

namespace RNS.GermainReciprocals

open RNS.BadWheels RNS.PatternUpperBound RNS.LinearForms

/-- **Routine.** The Sophie Germain pattern has two forms. -/
private theorem sophieGermainSystem_card : sophieGermainSystem.card = 2 :=
  Finset.card_pair (by decide)

/-- **Routine.** Both forms are primitive: (1, 0) and (2, 1) have positive leading coefficients and
share no factor. -/
private theorem sophieGermainSystem_primitive : primitive_forms sophieGermainSystem := by
  -- Take a form of the pattern.
  intro ℓ hℓ
  unfold sophieGermainSystem at hℓ
  -- Either it is (1, 0) ...
  rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
  · exact ⟨le_rfl, Nat.coprime_one_left 0⟩
  -- ... or it is (2, 1).
  · rw [Finset.mem_singleton] at hℓ'
    subst hℓ'
    exact ⟨by norm_num, Nat.coprime_one_right 2⟩

/-- **Routine.** A position is blocked when it is below the wheel and some form is a multiple of the
wheel there. -/
private theorem mem_blocked {L : Finset (ℕ × ℕ)} {q r : ℕ} :
    r ∈ blocked L q ↔ r < q ∧ ∃ ℓ ∈ L, (ℓ.1 * r + ℓ.2) % q = 0 := by
  unfold blocked
  rw [Finset.mem_filter, Finset.mem_range]

/-- **Key.**

**The bad factor of the Sophie Germain pattern is 1.** -/
private theorem germain_bad_factor (h_le : blocked_le_card) (h_eq : blocked_eq_card_iff) :
    bad_factor sophieGermainSystem = 1 := by
  -- The bad factor is a product over bad wheels; show each factor is 1 by showing there are none.
  unfold bad_factor
  apply Finset.prod_eq_one
  intro q hq
  -- Suppose some wheel q were bad.
  exfalso
  -- Then q is a prime dividing the bad product, larger than the number of forms (2).
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqP, hqd, _⟩ := Nat.mem_primeFactors.mp hq1
  rw [sophieGermainSystem_card] at hq2
  -- Both forms are primitive.
  have hcop : ∀ ℓ ∈ sophieGermainSystem, Nat.Coprime ℓ.1 ℓ.2 :=
    fun ℓ hℓ => (sophieGermainSystem_primitive ℓ hℓ).2
  -- q divides the bad product,
  have hdvd : (q : ℤ) ∣ bad_product sophieGermainSystem := Int.natCast_dvd.mpr hqd
  -- so it blocks fewer positions than there are forms,
  have hne : (blocked sophieGermainSystem q).card ≠ sophieGermainSystem.card :=
    fun h => ((h_eq _ q hqP hcop).mp h) hdvd
  -- and at most as many as forms.
  have hle := h_le sophieGermainSystem q hqP hcop
  -- So it blocks fewer than 2.
  rw [sophieGermainSystem_card] at hne hle
  -- q is odd (it is above 2).
  have hodd : q % 2 = 1 := Nat.odd_iff.mp (hqP.odd_of_ne_two (by omega))
  -- But position 0 is blocked (by the form n) ...
  have h0 : 0 ∈ blocked sophieGermainSystem q :=
    mem_blocked.mpr ⟨hqP.pos, (1, 0), by simp [sophieGermainSystem], by simp⟩
  -- ... and position (q − 1)/2 is blocked (by the form 2n + 1, which is then q).
  have h1 : (q - 1) / 2 ∈ blocked sophieGermainSystem q := by
    refine mem_blocked.mpr ⟨by omega, (2, 1), by simp [sophieGermainSystem], ?_⟩
    have h2 : 2 * ((q - 1) / 2) + 1 = q := by omega
    show (2 * ((q - 1) / 2) + 1) % q = 0
    rw [h2, Nat.mod_self]
  -- Two different blocked positions: at least 2. Contradiction.
  have h2 := Finset.one_lt_card.mpr ⟨_, h0, _, h1, by omega⟩
  omega

/-- **Routine.** The Sophie Germain positions counted by PatternReciprocals are the positions where
both forms are prime. -/
private theorem germain_count_eq (N : ℕ) :
    RNS.PatternReciprocals.position_count RNS.sophie_germain N =
      pattern_count sophieGermainSystem N := by
  unfold RNS.PatternReciprocals.position_count pattern_count
  apply congrArg Finset.card
  ext n
  simp [Finset.mem_filter, RNS.sophie_germain, sophieGermainSystem]

/-- The claim `germain_count_le`, from `PatternUpperBound.pattern_count_le` and BadWheels' two
counts. -/
theorem germain_count_le_step (h_count : pattern_count_le) (h_le : blocked_le_card)
    (h_eq : blocked_eq_card_iff) : germain_count_le := by
  -- The pattern bound for two forms gives a constant and a starting point.
  obtain ⟨C, N₀, hC⟩ := h_count 2 (by norm_num)
  -- Use them.
  refine ⟨C, N₀, fun N hN => ?_⟩
  -- Apply the bound to the Sophie Germain pattern.
  have h := hC sophieGermainSystem sophieGermainSystem_primitive sophieGermainSystem_card N hN
  -- Its bad factor is 1.
  rw [germain_bad_factor h_le h_eq, mul_one] at h
  -- And its count is the Sophie Germain count.
  rw [germain_count_eq]
  exact h

/-- The claim `germain_reciprocal_summable`, from `PatternReciprocals.summable_of_count_bound_rpow`
(with the power 2) and the count above. -/
theorem germain_reciprocal_summable_step
    (h_sum : RNS.PatternReciprocals.summable_of_count_bound_rpow) (h_c : germain_count_le) :
    germain_reciprocal_summable := by
  -- The general fact with the power 2, which is the square in the count bound.
  obtain ⟨C, N₀, hC⟩ := h_c
  exact h_sum RNS.sophie_germain 2 one_lt_two
    ⟨C, N₀, fun N hN => by rw [Real.rpow_two]; exact hC N hN⟩

end RNS.GermainReciprocals

#print axioms RNS.GermainReciprocals.germain_count_le_step
#print axioms RNS.GermainReciprocals.germain_reciprocal_summable_step
