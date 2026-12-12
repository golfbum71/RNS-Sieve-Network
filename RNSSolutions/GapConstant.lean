/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.SingularSeries.Conclusions
import RNSNetwork.Nodes.TwinConstant.Conclusions
import RNSNetwork.Nodes.GapConstant.Conclusions
import Mathlib

/-!
# Proofs for GapConstant

Imports claims only, never other nodes' proofs. The claims are steps taking
`SingularSeries.factor_multipliable` (and, for the classical form,
`TwinConstant.twin_prime_constant_eq_classical`) as named hypotheses, joined
in `RNSSolutions/Assemble.lean`.

Idea. Wheel by wheel, the factor for `{0, g}` is the twin factor times a
correction: 1 at the wheel 2 (both patterns block one position there), the
prime minus one over the prime minus two at an odd prime dividing `g` (one
blocked position instead of two), and 1 elsewhere. The corrections differ
from 1 only at finitely many wheels, so the infinite product of the factors
splits as the twin product times the finite product of the corrections
(`Multipliable.tprod_mul`, `tprod_eq_prod`).
-/

namespace RNS.GapConstant

/-- **Routine.**

The correction at one wheel. -/
private noncomputable def wheel_correction (g p : Nat) : ℝ :=
  if p ∣ g ∧ p ≠ 2 then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1

/-- **Routine.** The pair {0, g} covers one position of a wheel that divides g, and two otherwise. -/
private theorem w_pair (g p : Nat) : w {0, g} p = if p ∣ g then 1 else 2 := by
  unfold w
  -- The covered positions are the remainders of 0 and g.
  rw [Finset.image_insert, Finset.image_singleton, Nat.zero_mod]
  -- Two cases.
  split_ifs with h
  -- If the wheel divides g, both remainders are 0: one position.
  · rw [Nat.mod_eq_zero_of_dvd h]
    simp
  -- Otherwise g's remainder is not 0: two positions.
  · have h0 : g % p ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
    exact Finset.card_pair (Ne.symm h0)

/-- **Routine.** The pattern {0, g} has two members when g is not 0. -/
private theorem card_pair_zero {g : Nat} (hg : g ≠ 0) : ({0, g} : Finset Nat).card = 2 :=
  Finset.card_pair (Ne.symm hg)

/-- **Key.** At each wheel, the factor for the gap is the twin factor times the correction. -/
private theorem factor_gap {g : Nat} (hg0 : g ≠ 0) (hg : Even g) (p : Nat) (hp : p.Prime) :
    singular_series_factor {0, g} p = singular_series_factor {0, 2} p * wheel_correction g p := by
  -- 2 divides g (g is even).
  have h2 : (2 : Nat) ∣ g := even_iff_two_dvd.mp hg
  unfold singular_series_factor wheel_correction
  -- Both patterns have two members; use the covered counts above.
  rw [card_pair_zero hg0, card_pair_zero (by norm_num : (2 : Nat) ≠ 0), w_pair g p, w_pair 2 p]
  -- Two cases.
  by_cases hp2 : p = 2
  -- At the wheel 2: both patterns cover one position, and the correction is 1.
  · subst hp2
    simp [h2]
  -- At an odd wheel: it does not divide 2, so the twin pattern covers two positions.
  · have h2p : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    rw [if_neg h2p]
    -- Two cases.
    by_cases hpg : p ∣ g
    -- If the wheel divides g, the gap pattern covers one position and the correction is (p − 1)/(p
    -- − 2):
    · rw [if_pos hpg, if_pos ⟨hpg, hp2⟩]
      -- p is at least 3,
      have h3 : 3 ≤ p := by have := hp.two_le; omega
      have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
      -- so p − 1 and p − 2 are not zero,
      have hne1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hne2 : (p : ℝ) - 2 ≠ 0 := by linarith
      -- and the algebra checks.
      norm_num
      field_simp
    -- Otherwise both patterns cover two positions and the correction is 1.
    · rw [if_neg hpg, if_neg (fun h => hpg h.1)]
      ring

/-- **Routine.**

The wheels where the correction is not 1. -/
private noncomputable def correction_support (g : Nat) : Finset Nat.Primes :=
  (g.primeFactors.filter (fun p => p ≠ 2)).preimage (Subtype.val : Nat.Primes → Nat)
    Subtype.val_injective.injOn

/-- **Routine.** Away from the odd prime factors of g the correction is 1. -/
private theorem wheel_correction_out {g : Nat} (hg0 : g ≠ 0) :
    ∀ p ∉ correction_support g, wheel_correction g (p : Nat) = 1 := by
  -- Take a wheel outside the support.
  intro p hp
  unfold wheel_correction
  -- If the correction were not 1, the wheel would divide g and not be 2,
  rw [if_neg]
  rintro ⟨hpg, hp2⟩
  -- putting it in the support. Contradiction.
  apply hp
  unfold correction_support
  exact Finset.mem_preimage.mpr
    (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨p.2, hpg, hg0⟩, hp2⟩)

/-- **Routine.** Over its support, the corrections multiply to the network's
`odd_divisor_correction`. -/
private theorem wheel_correction_prod {g : Nat} :
    ∏ p ∈ correction_support g, wheel_correction g (p : Nat) = odd_divisor_correction g := by
  -- Both are products over the odd prime factors of g, written two ways.
  unfold correction_support odd_divisor_correction
  refine (Finset.prod_preimage (Subtype.val : Nat.Primes → Nat) _ Subtype.val_injective.injOn (wheel_correction g)
    (fun x hx hnr => (hnr ⟨(⟨x, (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hx).1).1⟩ :
      {p : Nat // p.Prime}), rfl⟩).elim)).trans ?_
  -- Term by term, the correction is (p − 1)/(p − 2) there.
  refine Finset.prod_congr rfl (fun x hx => ?_)
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
  unfold wheel_correction
  rw [if_pos ⟨(Nat.mem_primeFactors.mp hx1).2.1, hx2⟩]

/-- The claim `gap_constant_eq_twin_mul`, from `SingularSeries.factor_multipliable` (the infinite
products converge). -/
theorem gap_constant_eq_twin_mul_step (hmul : RNS.SingularSeries.factor_multipliable) :
    gap_constant_eq_twin_mul := by
  -- Take an even nonzero gap.
  intro g hg0 hg
  -- The twin product converges,
  have hf : Multipliable (fun p : Nat.Primes => singular_series_factor {0, 2} p) :=
    hmul {0, 2} (by decide)
  -- and the correction product converges (all but finitely many factors are 1).
  have hr : Multipliable (fun p : Nat.Primes => wheel_correction g p) :=
    multipliable_of_ne_finset_one (wheel_correction_out hg0)
  -- The gap constant is the product over all prime wheels.
  unfold hardy_littlewood_constant
  -- Replace each factor by twin factor × correction (key lemma).
  rw [show (fun p : Nat.Primes => singular_series_factor {0, g} p) =
      fun p : Nat.Primes => singular_series_factor {0, 2} p * wheel_correction g p from
    funext fun p => factor_gap hg0 hg p p.2]
  -- Split the product, and the correction product is a finite product equal to
  -- `odd_divisor_correction`.
  rw [hf.tprod_mul hr, tprod_eq_prod (wheel_correction_out hg0), wheel_correction_prod]

/-- The claim `gap_constant_classical`, from the claim above and
`TwinConstant.twin_prime_constant_eq_classical`. -/
theorem gap_constant_classical_step (hmul : RNS.SingularSeries.factor_multipliable)
    (htwin : RNS.TwinConstant.twin_prime_constant_eq_classical) : gap_constant_classical := by
  intro g hg0 hg
  -- Apply the claim above,
  rw [gap_constant_eq_twin_mul_step hmul g hg0 hg]
  unfold RNS.TwinConstant.twin_prime_constant_eq_classical at htwin
  -- then replace the twin constant by the classical one.
  rw [htwin]

/-- **Routine.** For the gap 6 the correction is 2: the only odd prime dividing 6 is 3. -/
private theorem six_correction : odd_divisor_correction 6 = 2 := by
  -- The odd prime factors of 6 are just {3}:
  have hs : (6 : Nat).primeFactors.filter (fun p => p ≠ 2) = {3} := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp, hd, -⟩, h2⟩
      -- any such prime is at most 6; check each candidate.
      have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
      interval_cases p <;> first | rfl | (exfalso; revert hp hd h2; decide)
    · rintro rfl
      exact ⟨⟨Nat.prime_three, by norm_num, by norm_num⟩, by norm_num⟩
  -- So the correction is (3 − 1)/(3 − 2) = 2.
  unfold odd_divisor_correction
  rw [hs, Finset.prod_singleton]
  norm_num

/-- The claim `sexy_constant_eq_two_twin`, from `SingularSeries.factor_multipliable`. -/
theorem sexy_constant_eq_two_twin_step (hmul : RNS.SingularSeries.factor_multipliable) :
    sexy_constant_eq_two_twin := by
  unfold sexy_constant_eq_two_twin
  -- Apply the gap formula with gap 6, and the correction 2.
  rw [gap_constant_eq_twin_mul_step hmul 6 (by norm_num) (by decide), six_correction]
  ring

/-- The claim `goldbach_constant`, from `SingularSeries.factor_multipliable`. -/
theorem goldbach_constant_step (hmul : RNS.SingularSeries.factor_multipliable) :
    goldbach_constant := by
  -- Take an even nonzero N.
  intro N hN0 hN
  -- Rewrite the right side as the constant for the gap N.
  rw [← gap_constant_eq_twin_mul_step hmul N hN0 hN]
  -- The Goldbach constant and the gap-N constant are products of the same factors:
  unfold goldbach_constant_of hardy_littlewood_constant
  congr 1
  funext p
  -- at each wheel, the pattern for n and N − n covers the same number of positions as {0, N}.
  unfold singular_series_factor w
  rw [card_pair_zero hN0, Finset.image_insert, Finset.image_singleton, Nat.zero_mod]
  norm_num

#print axioms RNS.GapConstant.gap_constant_eq_twin_mul_step
#print axioms RNS.GapConstant.gap_constant_classical_step
#print axioms RNS.GapConstant.sexy_constant_eq_two_twin_step
#print axioms RNS.GapConstant.goldbach_constant_step

end RNS.GapConstant
