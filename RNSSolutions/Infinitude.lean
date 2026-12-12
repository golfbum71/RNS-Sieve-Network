/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.Nat.Squarefree       -- `Nat.sq_mul_squarefree`
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push               -- `push Not`
import RNSNetwork.Nodes.Infinitude.Conclusions

/-!
# Proofs for Infinitude

Rests on no other node. Tactic proofs are copied from `rns_sieve_6.lean`.

One adaptation: `rns_sieve_6.lean` (v5.1) switched to `exists_sq_mul_squarefree`,
whose witnesses come in the order (square part, square-free part). At the
Mathlib version pinned here that name does not exist, and
`Nat.sq_mul_squarefree` gives them in the order (square-free part, square
part). So `aOf`/`bOf` are extracted as in the source's earlier v4 file; their
meanings (square-free part, square part) are the same.
-/

namespace RNS.Infinitude

/-- **Routine.** Everything in the list of active wheels is a prime. -/
private theorem mem_active_primes_is_prime (limit : Nat) (q : Nat)
    (hq : q ∈ active_primes limit) : q.Prime := by
  unfold active_primes at hq
  exact (Finset.mem_filter.mp hq).2

/-- **Routine.** The combined cycle (product of the wheels) is positive. -/
private theorem primorial_modulus_pos (limit : Nat) : 0 < primorial_modulus limit := by
  unfold primorial_modulus
  -- A product of positive numbers is positive; each wheel is a prime, hence positive.
  apply Finset.prod_pos
  intro q hq
  exact (mem_active_primes_is_prime limit q hq).pos

/-- **Routine.** Every active wheel divides the combined cycle. -/
private theorem active_prime_dvd_primorial_modulus (limit : Nat) (q : Nat)
    (hq : q ∈ active_primes limit) : q ∣ primorial_modulus limit := by
  unfold primorial_modulus
  exact Finset.dvd_prod_of_mem id hq

/-- The claim `euclid_primes_unbounded` (Euclid). -/
theorem euclid_primes_unbounded_holds : euclid_primes_unbounded := by
  unfold euclid_primes_unbounded
  -- Take any limit.
  intro limit
  -- Let N be the combined cycle plus one.
  set N := primorial_modulus limit + 1 with hNdef
  -- N is at least 2 (the cycle is at least 1).
  have hN2 : 2 ≤ N := by
    have := primorial_modulus_pos limit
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
  have hp_mem : p ∈ active_primes limit := by
    unfold active_primes
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, hp_prime⟩
  -- so p divides the combined cycle.
  have hp_dvd_primorial : p ∣ primorial_modulus limit :=
    active_prime_dvd_primorial_modulus limit p hp_mem
  -- p divides both the cycle and the cycle plus one, so p divides 1,
  have hp_dvd_one : p ∣ 1 := by
    have hiff := Nat.dvd_add_right hp_dvd_primorial (c := 1)
    have hp_dvd_N' : p ∣ primorial_modulus limit + 1 := hNdef ▸ hp_dvd_N
    exact hiff.mp hp_dvd_N'
  -- so p = 1, which is not prime. Contradiction.
  have hp1 : p = 1 := Nat.dvd_one.mp hp_dvd_one
  exact hp_prime.one_lt.ne' hp1

/-- **Key.** The counting proof: if every prime were below the limit, the numbers up to (cycle + 2)²
could not all be built. -/
private theorem wheel_supply_aux (limit : Nat) (hbound : ∀ p, p.Prime → p < limit) :
    False := by
  -- Let M be the combined cycle; it is positive.
  set M := primorial_modulus limit with hMdef
  have hMpos : 0 < M := primorial_modulus_pos limit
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
  -- The square-free part is at most M:
  have ha_le : ∀ n ∈ Finset.Icc 1 X, aOf n ≤ M := by
    intro n hn
    obtain ⟨heq, hsf⟩ := hspec n
    -- its prime factors are all below the limit, so all are active wheels;
    have ha_pf_sub : (aOf n).primeFactors ⊆ active_primes limit := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqlt : q < limit := hbound q hqp
      unfold active_primes
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hqlt, hqp⟩
    -- being square-free, it is the product of its prime factors;
    have ha_eq : ∏ q ∈ (aOf n).primeFactors, q = aOf n := by
      have h := Nat.prod_primeFactors_sdiff_of_squarefree hsf
        (Finset.empty_subset (aOf n).primeFactors)
      simpa using h
    -- so it divides the product of all the wheels, M,
    have ha_dvd : aOf n ∣ M := by
      rw [hMdef]
      unfold primorial_modulus
      rw [← ha_eq]
      exact Finset.prod_dvd_prod_of_subset (aOf n).primeFactors (active_primes limit) id
        ha_pf_sub
    -- and so it is at most M.
    exact Nat.le_of_dvd hMpos ha_dvd
  -- The square root part is at most M + 2:
  have hb_le : ∀ n ∈ Finset.Icc 1 X, bOf n ≤ M + 2 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    obtain ⟨heq, hsf⟩ := hspec n
    -- suppose it were bigger;
    by_contra hblt
    push Not at hblt
    -- then its square is bigger than (M + 2)², which is X;
    have hb2 : (M + 2) ^ 2 < (bOf n) ^ 2 := Nat.pow_lt_pow_left hblt (by norm_num)
    -- the square-free part is at least 1,
    have han0 : aOf n ≠ 0 := by
      intro ha0
      rw [ha0, Nat.mul_zero] at heq
      omega
    have hanpos : 1 ≤ aOf n := Nat.one_le_iff_ne_zero.mpr han0
    -- so n = square × square-free is at least the square, bigger than X,
    have hcalc : (bOf n) ^ 2 ≤ (bOf n) ^ 2 * aOf n := by
      calc (bOf n) ^ 2 = (bOf n) ^ 2 * 1 := by ring
        _ ≤ (bOf n) ^ 2 * aOf n := Nat.mul_le_mul_left _ hanpos
    rw [heq] at hcalc
    have hnX : n ≤ X := hn.2
    rw [hXdef] at hnX
    -- contradicting n ≤ X.
    omega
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
    exact ⟨by have := hb_le n hn; omega, by have := ha_le n hn; omega⟩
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

/-- The claim `squarefree_counting_no_finite_supply`: it is exactly the counting lemma above. -/
theorem squarefree_counting_no_finite_supply_holds : squarefree_counting_no_finite_supply := by
  unfold squarefree_counting_no_finite_supply
  exact wheel_supply_aux

end RNS.Infinitude

#print axioms RNS.Infinitude.euclid_primes_unbounded_holds
#print axioms RNS.Infinitude.squarefree_counting_no_finite_supply_holds
