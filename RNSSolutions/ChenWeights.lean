/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.ChenWeights.Conclusions
import RNSNetwork.Nodes.AlmostPrimeWindow.Conclusions
import RNSSolutions.Shared.WheelFacts
import Mathlib

/-!
# Proofs for ChenWeights

Imports claims only, never other nodes' proofs. Rests on
`AlmostPrimeWindow.window_almost_prime`, taken as a named hypothesis and joined
in `RNSSolutions/Assemble.lean`.

Idea. Below the cube of the cutoff, a number above 1 all of whose prime factors
are at least the cutoff is prime or a product of two primes
(`window_almost_prime`), so it has at most two prime factors. If a number with
three or more prime factors has exactly one wheel dividing it, and not its
square, then dividing by that wheel leaves a number with no wheel factor, below
the cube, with exactly two prime factors: the two primes, the smaller first
(shared `WheelFacts.split_below_cube`), give one of the counted ways. Otherwise
two wheels, or a wheel and its square, already take the weight to zero.
-/

namespace RNS.ChenWeights

/-- **Routine.**

Below the cube of `y`, a nonzero number whose prime factors are all at least `y` has at most two
prime factors (from `window_almost_prime`; 1 has none). -/
private theorem cardFactors_le_two (h : RNS.AlmostPrimeWindow.window_almost_prime) {y n : Nat}
    (hn : n ≠ 0) (hny : n < y ^ 3) (hl : ∀ r, r.Prime → r ∣ n → y ≤ r) :
    ArithmeticFunction.cardFactors n ≤ 2 := by
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · -- No wheel below `y` divides `n`.
    have hfree : RNS.AlmostPrimeWindow.wheel_free y n := by
      intro q hq hqd
      unfold active_primes at hq
      obtain ⟨hqr, hqp⟩ := Finset.mem_filter.mp hq
      have := hl q hqp hqd
      have := Finset.mem_range.mp hqr
      omega
    -- So `n` is prime (one factor) or a product of two primes (two factors).
    rcases h y n h1 (by rw [show y * y * y = y ^ 3 by ring]; exact hny) hfree with hp | hs
    · rw [ArithmeticFunction.cardFactors_apply_prime hp]
      omega
    · have h2 : ArithmeticFunction.cardFactors n = 2 := hs.2
      omega
  · -- `n = 1` has no prime factors.
    interval_cases n <;> simp_all

/-- **Key.** If `n` has more than two prime factors, exactly one wheel `p` divides it and `p²` does
not, then `n` is `p` times two primes at least `y`, the smaller first: a Chen triple. -/
private theorem exists_chen_triple (h : RNS.AlmostPrimeWindow.window_almost_prime) {y n p : Nat}
    (hn0 : n ≠ 0) (hny : n < y ^ 3) (hΩ : ¬ ArithmeticFunction.cardFactors n ≤ 2)
    (hpf : p ∈ n.primeFactors) (hpy : p < y)
    (honly : ∀ r, r.Prime → r ∣ n → r < y → r = p) (hsq : ¬ p ^ 2 ∣ n) :
    (chen_triples y n).Nonempty := by
  obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hpf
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
  -- So m has exactly 2 prime factors (at most 2, and n has more than 2),
  have hΩm2 : ArithmeticFunction.cardFactors m = 2 := by
    have := cardFactors_le_two h hm0 hmn hmlarge
    omega
  -- so m is above 1 and not prime,
  have hm1 : 1 < m := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · exact h1
    · interval_cases m <;> simp at hΩm2
  have hmp : ¬ m.Prime := fun hmp => by
    rw [ArithmeticFunction.cardFactors_apply_prime hmp] at hΩm2
    omega
  -- and it is two primes at least y, the smaller first.
  obtain ⟨q₁, q₂, hq₁p, hq₂p, hyq₁, hq₁q₂, hq⟩ := RNS.WheelFacts.split_below_cube hm1 hmp
    (by rw [show y * y * y = y ^ 3 by ring]; exact hmn) hmlarge
  -- So n = p × q₁ × q₂.
  have hn_eq : p * q₁ * q₂ = n := by rw [mul_assoc, ← hq, ← hm]
  -- That triple is a Chen triple: p small, y ≤ q₁ ≤ q₂, product n, all prime factors of n.
  refine ⟨(p, q₁, q₂), ?_⟩
  unfold chen_triples
  refine Finset.mem_filter.mpr ⟨?_, hpy, hyq₁, hq₁q₂, hn_eq⟩
  refine Finset.mem_product.mpr ⟨hpf, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · exact Nat.mem_primeFactors.mpr ⟨hq₁p, ⟨p * q₂, by rw [← hn_eq]; ring⟩, hn0⟩
  · exact Nat.mem_primeFactors.mpr ⟨hq₂p, ⟨p * q₁, by rw [← hn_eq]; ring⟩, hn0⟩

/-- The claim `chen_weight_le` (Chen's weight), from `AlmostPrimeWindow.window_almost_prime`. -/
theorem chen_weight_le_step (h : RNS.AlmostPrimeWindow.window_almost_prime) : chen_weight_le := by
  -- Take n below y³.
  intro y n hny
  -- The three counts are not negative.
  have ha0 : (0 : ℝ) ≤ ((small_factors y n).card : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ ((chen_triples y n).card : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ ((small_square_factors y n).card : ℝ) := Nat.cast_nonneg _
  -- If n has at most two prime factors, the weight is at most 1 because the subtracted counts are
  -- not negative.
  by_cases hΩ : ArithmeticFunction.cardFactors n ≤ 2
  · rw [if_pos hΩ]
    linarith
  -- Otherwise we need the weight to be at most 0; and n is not 0 (0 has no prime factors).
  rw [if_neg hΩ]
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hΩ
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
    refine cardFactors_le_two h hn0 hny (fun r hr hrn => ?_)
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
  -- p divides n and is below y.
  have hpmem : p ∈ small_factors y n := by rw [hp]; exact Finset.mem_singleton_self p
  unfold small_factors at hpmem
  obtain ⟨hpf, hpy⟩ := Finset.mem_filter.mp hpmem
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
  -- Otherwise a Chen triple (lemma above) gives the second situation.
  right; left
  exact ⟨by omega, Finset.card_pos.mpr (exists_chen_triple h hn0 hny hΩ hpf hpy honly hsq)⟩

#print axioms RNS.ChenWeights.chen_weight_le_step

end RNS.ChenWeights
