/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.ChenWeights.Conclusions
import Mathlib

/-!
# Proofs for ChenWeights

Imports claims only, never other nodes' proofs. Rests on no other node.

Idea. A number all of whose prime factors are at least the cutoff is at least
the cutoff raised to its number of prime factors. So below the cube of the
cutoff such a number has at most two prime factors. If a number with three or
more prime factors has exactly one wheel dividing it, and not its square,
then dividing by that wheel leaves a number with no wheel factor, below the
cube, with at least two prime factors: exactly two, the smallest factor
first, which is one of the counted ways. Otherwise two wheels, or a wheel and
its square, already take the weight to zero.
-/

namespace RNS.ChenWeights

/-- **Routine.**

A number whose prime factors are all at least `y` is at least `y` to its
number of prime factors. -/
private theorem pow_cardFactors_le {y n : Nat} (hn : n ≠ 0)
    (h : ∀ r, r.Prime → r ∣ n → y ≤ r) : y ^ ArithmeticFunction.cardFactors n ≤ n := by
  -- Every prime factor in the list is at least y.
  have hmem : ∀ x ∈ (n.primeFactorsList : Multiset Nat), y ≤ x := by
    intro x hx
    have hx' : x ∈ n.primeFactorsList := Multiset.mem_coe.mp hx
    exact h x (Nat.prime_of_mem_primeFactorsList hx') (Nat.dvd_of_mem_primeFactorsList hx')
  -- So y^(number of factors) ≤ product of the factors,
  have hp := Multiset.pow_card_le_prod hmem
  -- and that product is n.
  rw [Multiset.coe_card, Multiset.prod_coe, Nat.prod_primeFactorsList hn] at hp
  rw [ArithmeticFunction.cardFactors_apply]
  exact hp

/-- **Key.**

Below the cube of `y`, a number whose prime factors are all at least `y`
has at most two prime factors. -/
private theorem cardFactors_le_two {y n : Nat} (hn : n ≠ 0) (hny : n < y ^ 3)
    (h : ∀ r, r.Prime → r ∣ n → y ≤ r) : ArithmeticFunction.cardFactors n ≤ 2 := by
  -- Suppose n had three or more prime factors.
  by_contra hc
  -- y is at least 1 (y = 0 would make y³ = 0, but n < y³).
  have hy : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0; simp at hny
    · exact h0
  -- Then y³ ≤ y^(number of factors),
  have h3 : y ^ 3 ≤ y ^ ArithmeticFunction.cardFactors n :=
    Nat.pow_le_pow_right hy (by omega)
  -- which is at most n (lemma above), contradicting n < y³.
  have := pow_cardFactors_le hn h
  omega

/-- The claim `chen_weight_le` (Chen's weight). -/
theorem chen_weight_le_holds : chen_weight_le := by
  -- Take n from 1 up to below y³.
  intro y n hn1 hny
  -- n is not 0.
  have hn0 : n ≠ 0 := by omega
  -- The three counts are not negative.
  have ha0 : (0 : ℝ) ≤ ((small_factors y n).card : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ ((chen_triples y n).card : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ ((small_square_factors y n).card : ℝ) := Nat.cast_nonneg _
  -- If n has at most two prime factors, the weight is at most 1 because the subtracted counts are
  -- not negative.
  by_cases hΩ : ArithmeticFunction.cardFactors n ≤ 2
  · rw [if_pos hΩ]
    linarith
  -- Otherwise we need the weight to be at most 0.
  rw [if_neg hΩ]
  -- It is enough to find one of three situations: two small prime factors; one small factor and a
  -- Chen triple; or one small factor and a squared small factor.
  suffices hcase : 2 ≤ (small_factors y n).card ∨
      (1 ≤ (small_factors y n).card ∧ 1 ≤ (chen_triples y n).card) ∨
      (1 ≤ (small_factors y n).card ∧ 1 ≤ (small_square_factors y n).card) by
    -- In each situation the subtracted halves add up to at least 1.
    rcases hcase with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (2 : ℝ) ≤ ((small_factors y n).card : ℝ) := by exact_mod_cast h
      linarith
    · have : (1 : ℝ) ≤ ((small_factors y n).card : ℝ) := by exact_mod_cast h1
      have : (1 : ℝ) ≤ ((chen_triples y n).card : ℝ) := by exact_mod_cast h2
      linarith
    · have : (1 : ℝ) ≤ ((small_factors y n).card : ℝ) := by exact_mod_cast h1
      have : (1 : ℝ) ≤ ((small_square_factors y n).card : ℝ) := by exact_mod_cast h2
      linarith
  -- No wheel dividing `n` is impossible.
  have hne : (small_factors y n).card ≠ 0 := by
    intro h0
    apply hΩ
    refine cardFactors_le_two hn0 hny (fun r hr hrn => ?_)
    by_contra hlt
    have hmem : r ∈ small_factors y n := by
      unfold small_factors
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩, by omega⟩
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hmem
    exact Finset.notMem_empty r hmem
  -- Either at least two small factors (done) ...
  rcases Nat.lt_or_ge 1 (small_factors y n).card with h2 | h1
  · left; omega
  -- ... or exactly one small factor, p.
  have hone : (small_factors y n).card = 1 := by omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hone
  -- p divides n, is prime and is below y.
  have hpmem : p ∈ small_factors y n := by rw [hp]; exact Finset.mem_singleton_self p
  unfold small_factors at hpmem
  obtain ⟨hpf, hpy⟩ := Finset.mem_filter.mp hpmem
  obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hpf
  -- every prime factor of `n` below `y` is `p`
  have honly : ∀ r, r.Prime → r ∣ n → r < y → r = p := by
    intro r hr hrn hry
    have : r ∈ small_factors y n := by
      unfold small_factors
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩, hry⟩
    rw [hp] at this
    exact Finset.mem_singleton.mp this
  -- Two cases on whether p² divides n.
  by_cases hsq : p ^ 2 ∣ n
  -- If it does, that gives the third situation.
  · right; right
    refine ⟨by omega, Finset.card_pos.mpr ⟨p, ?_⟩⟩
    unfold small_square_factors
    exact Finset.mem_filter.mpr ⟨hpf, hpy, hsq⟩
  -- Otherwise we find a Chen triple, the second situation.
  right; left
  refine ⟨by omega, Finset.card_pos.mpr ?_⟩
  -- the cofactor
  -- Write n = p × m.
  obtain ⟨m, hm⟩ := hpn
  -- m is not 0.
  have hm0 : m ≠ 0 := by rintro rfl; exact hn0 (by simpa using hm)
  -- Every prime factor of m is at least y:
  have hmlarge : ∀ r, r.Prime → r ∣ m → y ≤ r := by
    intro r hr hrm
    -- a smaller one would be p (the only small factor),
    by_contra hry
    have hrp : r = p := honly r hr (by rw [hm]; exact Dvd.dvd.mul_left hrm p) (by omega)
    subst hrp
    -- and then p² would divide n. Contradiction.
    apply hsq
    rw [hm, pow_two]
    exact mul_dvd_mul_left r hrm
  -- m is below y³ (it is at most n).
  have hmn : m < y ^ 3 := by
    have h2p := hpp.two_le
    have : m ≤ n := by rw [hm]; nlinarith
    omega
  -- n has one more prime factor than m.
  have hΩn : ArithmeticFunction.cardFactors n = 1 + ArithmeticFunction.cardFactors m := by
    rw [hm, ArithmeticFunction.cardFactors_mul hpp.ne_zero hm0,
      ArithmeticFunction.cardFactors_apply_prime hpp]
  -- So m has exactly 2 prime factors (at most 2 by the key lemma, and n has more than 2).
  have hΩm2 : ArithmeticFunction.cardFactors m = 2 := by
    have := cardFactors_le_two hm0 hmn hmlarge
    omega
  -- m is not 1.
  have hm1 : m ≠ 1 := by rintro rfl; simp at hΩm2
  -- Let q₁ be the smallest prime factor of m; it is at least y,
  have hq₁p : m.minFac.Prime := Nat.minFac_prime hm1
  have hq₁le : ∀ r, r.Prime → r ∣ m → m.minFac ≤ r :=
    fun r hr hrm => Nat.minFac_le_of_dvd hr.two_le hrm
  have hyq₁ : y ≤ m.minFac := hmlarge m.minFac hq₁p (Nat.minFac_dvd m)
  -- and write m = q₁ × q₂.
  obtain ⟨q₂, hq₂⟩ := Nat.minFac_dvd m
  generalize m.minFac = q₁ at hq₁p hq₁le hyq₁ hq₂
  -- q₂ is not 0,
  have hq₂0 : q₂ ≠ 0 := by rintro rfl; exact hm0 (by simpa using hq₂)
  -- and has exactly one prime factor,
  have hΩq₂ : ArithmeticFunction.cardFactors q₂ = 1 := by
    have h := ArithmeticFunction.cardFactors_mul hq₁p.ne_zero hq₂0
    rw [← hq₂, hΩm2, ArithmeticFunction.cardFactors_apply_prime hq₁p] at h
    omega
  -- so q₂ is prime,
  have hq₂p : q₂.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hΩq₂
  -- and q₁ ≤ q₂ (q₁ was the smallest).
  have hq₁q₂ : q₁ ≤ q₂ := hq₁le q₂ hq₂p (Dvd.intro_left q₁ hq₂.symm)
  -- So n = p × q₁ × q₂.
  have hn_eq : p * q₁ * q₂ = n := by rw [mul_assoc, ← hq₂, ← hm]
  -- That triple is a Chen triple: p small, y ≤ q₁ ≤ q₂, product n, all prime factors of n.
  refine ⟨(p, q₁, q₂), ?_⟩
  unfold chen_triples
  refine Finset.mem_filter.mpr ⟨?_, hpy, hyq₁, hq₁q₂, hn_eq⟩
  refine Finset.mem_product.mpr ⟨hpf, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · exact Nat.mem_primeFactors.mpr ⟨hq₁p, ⟨p * q₂, by rw [← hn_eq]; ring⟩, hn0⟩
  · exact Nat.mem_primeFactors.mpr ⟨hq₂p, ⟨p * q₁, by rw [← hn_eq]; ring⟩, hn0⟩

#print axioms RNS.ChenWeights.chen_weight_le_holds

end RNS.ChenWeights
