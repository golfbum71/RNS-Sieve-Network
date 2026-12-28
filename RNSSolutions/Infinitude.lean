/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.Nat.Squarefree       -- `Nat.sq_mul_squarefree`
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push               -- `push Not`
import RNSNetwork.Nodes.Infinitude.Conclusions
import RNSSolutions.Shared.WheelFacts

/-!
# Proofs for Infinitude

Rests on no other node. Adapted from `rns_sieve_6.lean`.

* Euclid's proof: the combined cycle plus one has a prime factor, and that
  prime divides neither the cycle nor 1, so it is not one of the wheels.
* The counting proof: every number is a square times a square-free number
  (`Nat.sq_mul_squarefree`). If every prime were below the limit, the
  square-free number would be at most the combined cycle, and there would be
  too few such pairs to build every number up to a large enough ceiling. In the
  proof `aOf` is the square-free part and `bOf` the square root of the square
  part.
-/

namespace RNS.Infinitude

/-- The claim `euclid_primes_unbounded` (Euclid). -/
theorem euclid_primes_unbounded_holds : euclid_primes_unbounded := by
  unfold euclid_primes_unbounded
  -- Take any limit.
  intro limit
  -- Let N be the combined cycle plus one.
  set N := primorial_modulus limit + 1 with hNdef
  -- N is at least 2 (the cycle is at least 1).
  have hN2 : 2 ≤ N := by
    have := WheelFacts.primorial_modulus_pos limit
    omega
  have hN1 : N ≠ 1 := by omega
  -- Let p be the smallest prime factor of N.
  set p := N.minFac with hpdef
  -- It is prime ...
  have hp_prime : p.Prime := Nat.minFac_prime hN1
  -- ... and divides N.
  have hp_dvd_N : p ∣ N := Nat.minFac_dvd N
  -- Claim: p is at least the limit. Suppose instead p were below the limit.
  refine ⟨p, hp_prime, ?_⟩
  by_contra hlt
  push Not at hlt
  -- Then p is one of the active wheels,
  have hp_mem : p ∈ active_primes limit :=
    WheelFacts.mem_active_primes.mpr ⟨hlt, hp_prime⟩
  -- so p divides the combined cycle.
  have hp_dvd_primorial : p ∣ primorial_modulus limit :=
    Finset.dvd_prod_of_mem id hp_mem
  -- p divides both the cycle and the cycle plus one, so p divides 1,
  have hp_dvd_one : p ∣ 1 := by
    have hiff := Nat.dvd_add_right hp_dvd_primorial (c := 1)
    have hp_dvd_N' : p ∣ primorial_modulus limit + 1 := hNdef ▸ hp_dvd_N
    exact hiff.mp hp_dvd_N'
  -- so p = 1, which is not prime. Contradiction.
  have hp1 : p = 1 := Nat.dvd_one.mp hp_dvd_one
  exact hp_prime.one_lt.ne' hp1

/-- **Step.** A square-free number whose prime factors are all below the limit is at most the combined
cycle: it is the product of its prime factors, and they are all active wheels. -/
private theorem squarefree_le_primorial_modulus {limit a : Nat} (hsf : Squarefree a)
    (hlt : ∀ q ∈ a.primeFactors, q < limit) : a ≤ primorial_modulus limit := by
  have hsub : a.primeFactors ⊆ active_primes limit := fun q hq =>
    WheelFacts.mem_active_primes.mpr ⟨hlt q hq, Nat.prime_of_mem_primeFactors hq⟩
  -- So it divides the product of all the wheels.
  have hdvd : ∏ q ∈ a.primeFactors, q ∣ primorial_modulus limit := by
    unfold primorial_modulus
    exact Finset.prod_dvd_prod_of_subset a.primeFactors (active_primes limit) id hsub
  rw [Nat.prod_primeFactors_of_squarefree hsf] at hdvd
  exact Nat.le_of_dvd (WheelFacts.primorial_modulus_pos limit) hdvd

/-- **Routine.** If a square times a positive number is at most another square, the first root is at
most the second. -/
private theorem le_of_sq_mul_le_sq {a b c : Nat} (ha : 0 < a) (h : b ^ 2 * a ≤ c ^ 2) : b ≤ c := by
  -- If b were bigger, its square alone would already be too big.
  by_contra hlt
  have hsq : c ^ 2 < b ^ 2 := Nat.pow_lt_pow_left (not_le.mp hlt) (by norm_num)
  exact absurd ((Nat.le_mul_of_pos_right (b ^ 2) ha).trans h) (not_le.mpr hsq)

/-- **Key.** The counting proof: if every prime were below the limit, the numbers up to (cycle + 2)²
could not all be built. -/
private theorem wheel_supply_aux (limit : Nat) (hbound : ∀ p, p.Prime → p < limit) :
    False := by
  -- Let M be the combined cycle.
  set M := primorial_modulus limit with hMdef
  -- Count the numbers from 1 up to X = (M + 2)².
  set X := (M + 2) ^ 2 with hXdef
  -- Every number is a square times a square-free number.
  have hdecomp : ∀ n : Nat, ∃ a b, b ^ 2 * a = n ∧ Squarefree a :=
    fun n => Nat.sq_mul_squarefree n
  -- For each n, pick such a pair: `aOf n` is the square-free part and `bOf n` the square root of
  -- the square part.
  set aOf : Nat → Nat := fun n => (hdecomp n).choose with haOfdef
  set bOf : Nat → Nat := fun n => (hdecomp n).choose_spec.choose with hbOfdef
  have hspec : ∀ n, (bOf n) ^ 2 * (aOf n) = n ∧ Squarefree (aOf n) :=
    fun n => (hdecomp n).choose_spec.choose_spec
  -- The square-free part is at most M,
  have ha_le : ∀ n, aOf n ≤ M := fun n =>
    squarefree_le_primorial_modulus (hspec n).2
      (fun q hq => hbound q (Nat.prime_of_mem_primeFactors hq))
  -- and the square root part is at most M + 2.
  have hb_le : ∀ n ∈ Finset.Icc 1 X, bOf n ≤ M + 2 := by
    intro n hn
    apply le_of_sq_mul_le_sq (Nat.pos_of_ne_zero (hspec n).2.ne_zero)
    rw [(hspec n).1]
    exact (Finset.mem_Icc.mp hn).2
  -- Different numbers give different pairs (the pair rebuilds the number).
  have hinj : Set.InjOn (fun n => (bOf n, aOf n)) (Finset.Icc 1 X) := by
    intro n1 _ n2 _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨heqb, heqa⟩ := heq
    have h1 := (hspec n1).1
    have h2 := (hspec n2).1
    rw [heqb, heqa] at h1
    omega
  -- Every pair lands in a box of (M + 3) × (M + 1) possibilities.
  have hmaps : ∀ n ∈ Finset.Icc 1 X,
      (bOf n, aOf n) ∈ (Finset.range (M + 3)) ×ˢ (Finset.range (M + 1)) := by
    intro n hn
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨by have := hb_le n hn; omega, by have := ha_le n; omega⟩
  -- So the count X is at most (M + 3)(M + 1).
  have hcard_le := Finset.card_le_card_of_injOn (fun n => (bOf n, aOf n)) hmaps hinj
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard_le
  -- The numbers from 1 to X number exactly X.
  have hIcc_card : (Finset.Icc 1 X).card = X := by
    rw [Nat.card_Icc]
    have hXpos : 0 < X := by rw [hXdef]; positivity
    omega
  rw [hIcc_card, hXdef] at hcard_le
  -- But X = (M + 2)² = M² + 4M + 4 is bigger than (M + 3)(M + 1) = M² + 4M + 3. Contradiction.
  nlinarith [hcard_le]

/-- The claim `squarefree_primes_unbounded`: it is exactly the counting lemma above. -/
theorem squarefree_primes_unbounded_holds : squarefree_primes_unbounded := by
  unfold squarefree_primes_unbounded
  exact wheel_supply_aux

end RNS.Infinitude

#print axioms RNS.Infinitude.euclid_primes_unbounded_holds
#print axioms RNS.Infinitude.squarefree_primes_unbounded_holds
