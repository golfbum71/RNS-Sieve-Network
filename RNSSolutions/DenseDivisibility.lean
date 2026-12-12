/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib
import RNSNetwork.Nodes.DenseDivisibility.Conclusions

/-!
# Proofs for DenseDivisibility

Imports claims only, never other nodes' proofs. Dense divisibility is proved
by bringing the wheels in one at a time (induction over the set of wheels):
if the target is at most the product without the new wheel, the earlier
factor still works; otherwise that whole earlier product is the factor,
because the new wheel is at most the bound. Primality is not used, only that
each wheel is at most the bound. The splitting claim is a step from the
first claim.
-/

namespace RNS.DenseDivisibility

/-- **Key.**

Bringing the wheels in one at a time: any finite set of numbers, each at
most the bound, has a densely divisible product. -/
theorem densely_divisible_of_le (y : Nat) (hy : 0 < y) (s : Finset Nat) :
    (∀ p ∈ s, p ≤ y) → densely_divisible y (∏ p ∈ s, p) := by
  -- Build the set up one number at a time.
  induction s using Finset.induction_on with
  -- With no numbers, the product is 1 and the target must be 1; use the factor 1.
  | empty =>
    intro _
    unfold densely_divisible
    intro R hR1 hRn
    rw [Finset.prod_empty] at hRn
    exact ⟨1, one_dvd _, hR1, by omega⟩
  -- Adding a number `a` (at most the bound) to a set `t` whose product already has the property.
  | insert a t hat ih =>
    intro hs
    -- `a` is at most the bound,
    have ha : a ≤ y := hs a (Finset.mem_insert_self a t)
    -- and so is every number of `t`.
    have ht : ∀ p ∈ t, p ≤ y := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    unfold densely_divisible
    -- Take a target between 1 and the new product.
    intro R hR1 hRn
    rw [Finset.prod_insert hat] at hRn ⊢
    -- If the target is at most the old product, the old factor still works (it divides the new
    -- product too).
    by_cases h : R ≤ ∏ p ∈ t, p
    · obtain ⟨d, hd, hdR, hRd⟩ := ih ht R hR1 h
      exact ⟨d, dvd_mul_of_dvd_right hd a, hdR, hRd⟩
    -- Otherwise use the whole old product as the factor: it is below the target,
    · refine ⟨∏ p ∈ t, p, Nat.dvd_mul_left _ a, by omega, ?_⟩
      -- and the target is at most a × old product,
      calc R ≤ a * ∏ p ∈ t, p := hRn
        -- which is at most bound × old product.
        _ ≤ y * ∏ p ∈ t, p := by gcongr

/-- The claim `smooth_densely_divisible`.

**Smooth cycles are densely divisible**, proved. -/
theorem smooth_densely_divisible_holds : smooth_densely_divisible := by
  intro y hy s hs
  -- The primes are at most the bound, so the lemma above applies.
  exact densely_divisible_of_le y hy s (fun p hp => (hs p hp).2)

/-- The claim `densely_divisible_factor`.

**Splitting the cycle**, as a step from `smooth_densely_divisible`: take
the factor it gives; its cofactor then satisfies the two bounds by
multiplying the factor's bounds through by the cofactor. -/
theorem densely_divisible_factor_step (h : smooth_densely_divisible) :
    densely_divisible_factor := by
  -- Take the setup and a target.
  intro y hy s hs R hR1 hRn
  -- The claim above gives a factor `d` of the product, with cofactor `e`.
  obtain ⟨d, ⟨e, he⟩, hdR, hRd⟩ := h y hy s hs R hR1 hRn
  -- The factor and target satisfy the first two bounds already; two more for the cofactor.
  refine ⟨d, e, he.symm, hdR, hRd, ?_, ?_⟩
  -- product = d × e ≤ target × e, since d ≤ target;
  · rw [he]
    exact Nat.mul_le_mul_right e hdR
  -- target × e ≤ bound × d × e = bound × product, since target ≤ bound × d.
  · rw [he, ← mul_assoc]
    exact Nat.mul_le_mul_right e hRd

/-- The claim `densely_divisible_factor`, proved outright by plugging in the claim above. -/
theorem densely_divisible_factor_holds : densely_divisible_factor :=
  densely_divisible_factor_step smooth_densely_divisible_holds

end RNS.DenseDivisibility

#print axioms RNS.DenseDivisibility.smooth_densely_divisible_holds
#print axioms RNS.DenseDivisibility.densely_divisible_factor_holds
