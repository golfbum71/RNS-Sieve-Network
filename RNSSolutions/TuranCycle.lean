/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.TuranCycle.Conclusions
import Mathlib.Data.Nat.Factorization.Basic          -- `Nat.Ioc_filter_dvd_card_eq_div`
import Mathlib.Algebra.Order.BigOperators.Ring.Finset -- `Finset.sum_le_sum_of_subset_of_nonneg`
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma -- `Finset.sum_comm`
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Proofs for TuranCycle

Imports claims only, never other nodes' proofs. Rests on no other node.

Built clean by `lake build RNSSolutions` on 2026-11-06; `#print axioms` shows only
the standard three.

Idea. Write each hit count as a sum, over the wheels, of 1 or 0; swap the
order of summation; then each wheel contributes its number of multiples among
the positions (`Nat.Ioc_filter_dvd_card_eq_div`). Squaring gives a double sum
over pairs of wheels, and a position is a multiple of both exactly when it is a
multiple of their least common multiple. For Turán's inequality, expand the
total of (size of `s` times `f` minus the total of `f`) squared; it equals the
right-hand side, and the points where `f` is zero alone contribute the left.
-/

namespace RNS.TuranCycle

/-- The claim `hits_sum`: count the pairs (position, wheel dividing it) two ways. -/
theorem hits_sum_holds : hits_sum := by
  intro W N
  -- A position's hits are the wheels that divide it.
  unfold hits
  -- Write each count as a sum of 1s.
  simp only [Finset.card_filter]
  -- Swap the order: sum over wheels first.
  rw [Finset.sum_comm (s := Finset.Ioc 0 N)]
  -- For each wheel, count its multiples among 1 to N,
  refine Finset.sum_congr rfl fun q _ => ?_
  -- which number N divided by the wheel, rounded down.
  rw [← Finset.card_filter, Nat.Ioc_filter_dvd_card_eq_div]

/-- The claim `hits_sq_sum`: count the triples (position, wheel, wheel) two ways. -/
theorem hits_sq_sum_holds : hits_sq_sum := by
  intro W N
  -- For each position, its hit count squared is the number of ordered pairs of wheels both dividing
  -- it,
  have key : ∀ m, (hits W m) ^ 2 =
      ∑ q ∈ W, ∑ r ∈ W, if Nat.lcm q r ∣ m then 1 else 0 := by
    intro m
    unfold hits
    -- (a product of two sums is a double sum),
    rw [Finset.card_filter, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    -- and both divide it exactly when their least common multiple does.
    by_cases hq : q ∣ m <;> by_cases hr : r ∣ m <;> simp [hq, hr, Nat.lcm_dvd_iff]
  -- Use that for every position.
  simp only [key]
  -- Swap the order of summation, twice,
  rw [Finset.sum_comm (s := Finset.Ioc 0 N)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm (s := Finset.Ioc 0 N)]
  refine Finset.sum_congr rfl fun r _ => ?_
  -- and count the multiples of each least common multiple up to N.
  rw [← Finset.card_filter, Nat.Ioc_filter_dvd_card_eq_div]

/-- The claim `turan_inequality` (Turán). -/
theorem turan_inequality_holds : turan_inequality := by
  intro s f
  -- Expand the square (size × count − total)² for one position.
  have hpt : ∀ m ∈ s, ((s.card : ℤ) * (f m : ℤ) - ∑ k ∈ s, (f k : ℤ)) ^ 2 =
      (s.card : ℤ) ^ 2 * (f m : ℤ) ^ 2 - 2 * (s.card : ℤ) * (∑ k ∈ s, (f k : ℤ)) * (f m : ℤ)
        + (∑ k ∈ s, (f k : ℤ)) ^ 2 := fun m _ => by ring
  -- Summing over all positions gives size × (size × sum of squares − total²).
  have hexp : ∑ m ∈ s, ((s.card : ℤ) * (f m : ℤ) - ∑ k ∈ s, (f k : ℤ)) ^ 2 =
      (s.card : ℤ) * ((s.card : ℤ) * (∑ m ∈ s, (f m : ℤ) ^ 2) - (∑ m ∈ s, (f m : ℤ)) ^ 2) := by
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  -- The positions with count zero contribute at most the whole sum (every term is a square, so not
  -- negative).
  have hle : ∑ m ∈ s.filter (fun m => f m = 0),
        ((s.card : ℤ) * (f m : ℤ) - ∑ k ∈ s, (f k : ℤ)) ^ 2
      ≤ ∑ m ∈ s, ((s.card : ℤ) * (f m : ℤ) - ∑ k ∈ s, (f k : ℤ)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).1)
      (fun _ _ _ => sq_nonneg _)
  -- Each zero-count position contributes exactly total².
  have hzero : ∀ m ∈ s.filter (fun m => f m = 0),
      ((s.card : ℤ) * (f m : ℤ) - ∑ k ∈ s, (f k : ℤ)) ^ 2 = (∑ k ∈ s, (f k : ℤ)) ^ 2 := by
    intro m hm
    rw [(Finset.mem_filter.mp hm).2, Nat.cast_zero, mul_zero, zero_sub, neg_sq]
  -- So (number of zero-count positions) × total² is at most the whole sum.
  rw [Finset.sum_congr rfl hzero, Finset.sum_const, nsmul_eq_mul, hexp] at hle
  exact hle

/-- The claim `turan_wheels`: Turán's inequality with the wheel hit counts. -/
theorem turan_wheels_holds : turan_wheels := by
  intro W N
  -- Apply Turán to the positions 1 to N and the hit counts.
  have h := turan_inequality_holds (Finset.Ioc 0 N) (hits W)
  -- The positions with zero hits are exactly the survivors up to N.
  have hS : (Finset.Ioc 0 N).filter (fun m => hits W m = 0) = survivors_upto W N := by
    ext m
    simp only [survivors_upto, hits, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, by intro q hq; exact h3 hq⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, by intro q hq; exact h3 hq⟩
  -- The sum of the hits is the sum of N/q (first claim), as whole numbers with signs.
  have h1 : (∑ m ∈ Finset.Ioc 0 N, (hits W m : ℤ)) = ∑ q ∈ W, ((N / q : Nat) : ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, hits_sum_holds W N]
  -- The sum of the squared hits is the sum over pairs of N/lcm (second claim):
  have h2 : (∑ m ∈ Finset.Ioc 0 N, (hits W m : ℤ) ^ 2) =
      ∑ q ∈ W, ∑ r ∈ W, ((N / Nat.lcm q r : Nat) : ℤ) := by
    have := hits_sq_sum_holds W N
    -- move the casts outside the sums on both sides,
    have e1 : (∑ m ∈ Finset.Ioc 0 N, (hits W m : ℤ) ^ 2) =
        ((∑ m ∈ Finset.Ioc 0 N, (hits W m) ^ 2 : Nat) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun m _ => (Nat.cast_pow _ _).symm
    have e2 : (∑ q ∈ W, ∑ r ∈ W, ((N / Nat.lcm q r : Nat) : ℤ)) =
        ((∑ q ∈ W, ∑ r ∈ W, N / Nat.lcm q r : Nat) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun q _ => (Nat.cast_sum _ _).symm
    -- and apply the claim.
    rw [e1, e2, this]
  -- Substitute all three, and the number of positions is N.
  rw [hS, h1, h2, Nat.card_Ioc, Nat.sub_zero] at h
  exact h

end RNS.TuranCycle

#print axioms RNS.TuranCycle.hits_sum_holds
#print axioms RNS.TuranCycle.hits_sq_sum_holds
#print axioms RNS.TuranCycle.turan_inequality_holds
#print axioms RNS.TuranCycle.turan_wheels_holds
