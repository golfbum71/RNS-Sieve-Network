/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.Field.GeomSum           -- `geom_sum_eq`
import Mathlib.NumberTheory.ArithmeticFunction.Misc -- `ArithmeticFunction.sigma`
import Mathlib.NumberTheory.Harmonic.Bounds     -- `log_add_one_le_harmonic`
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RNSNetwork.Nodes.SurvivorCount.Conclusions
import RNSNetwork.Nodes.ShareBounds.Conclusions

/-!
# Proofs for ShareBounds

Imports claims only, never other nodes' proofs. Both claims are proved as
steps from `SurvivorCount`'s `general_survivor_count` and
`twin_survivor_count`, taken as named hypotheses; `RNSSolutions/Assemble.lean`
plugs in the finished proofs.

The harmonic step: every number from 1 to `N` divides the product, over the
primes up to `N`, of each prime to the power `N`. So the sum of their
reciprocals is at most the sum of reciprocals of that product's divisors,
which is the sum of its divisors divided by it. That ratio is a product over
the primes (the divisor sum is multiplicative), and each prime's factor is a
finite geometric sum, at most the prime over the prime minus 1.
-/

namespace RNS.ShareBounds

open RNS.SurvivorCount

/-- **Routine.**

The active wheels below `limit` are primes below `limit`. -/
private theorem mem_active {limit q : Nat} (hq : q ∈ active_primes limit) :
    q.Prime ∧ q < limit := by
  have h := Finset.mem_filter.mp hq
  exact ⟨h.2, Finset.mem_range.mp h.1⟩

/-- **Routine.**

A finite geometric sum in a prime, divided by its top power, is at most
the prime over the prime minus 1. -/
private theorem geom_factor_le (q N : Nat) (hq : 2 ≤ q) :
    (∑ i ∈ Finset.range (N + 1), (q : Real) ^ i) / (q : Real) ^ N ≤ (q : Real) / ((q : Real) - 1) := by
  -- q is at least 2, so q ≠ 1 and q − 1 > 0,
  have hq' : (2 : Real) ≤ q := by exact_mod_cast hq
  have hq1 : (q : Real) ≠ 1 := by linarith
  have hpos : (0 : Real) < (q : Real) - 1 := by linarith
  -- and q^N is positive.
  have hqN : (0 : Real) < (q : Real) ^ N := by positivity
  -- Sum the geometric series, (q^(N+1) − 1)/(q − 1), and clear denominators.
  rw [geom_sum_eq hq1, div_div, div_le_div_iff₀ (by positivity) hpos]
  -- q × (q − 1) × q^N = q^(N+1) × (q − 1).
  have e : (q : Real) * (((q : Real) - 1) * (q : Real) ^ N) = (q : Real) ^ (N + 1) * ((q : Real) - 1) := by
    ring
  -- Then (q^(N+1) − 1) × q ≤ q^(N+1) × q follows.
  nlinarith

/-- **Key.**

**The harmonic sum up to `N` is at most the product, over the primes up to
`N`, of the prime over the prime minus 1.** -/
private theorem harmonic_le_prod (N : Nat) :
    ∑ n ∈ Finset.Icc 1 N, (1 / (n : Real))
      ≤ ∏ q ∈ active_primes (N + 1), ((q : Real) / ((q : Real) - 1)) := by
  -- The active wheels are primes.
  have hS : ∀ q ∈ active_primes (N + 1), q.Prime := fun q hq => (mem_active hq).1
  -- The product of the prime powers q^N is not zero.
  have hM0 : (∏ q ∈ active_primes (N + 1), q ^ N) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hS q hq).ne_zero
  -- every number from 1 to `N` divides the product of the prime powers
  have hsub : Finset.Icc 1 N ⊆ (∏ q ∈ active_primes (N + 1), q ^ N).divisors := by
    -- Take n from 1 to N; it is nonzero.
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    -- It divides the product: write n as the product of its prime powers,
    refine Nat.mem_divisors.mpr ⟨?_, hM0⟩
    rw [Nat.prod_primeFactors_pow_factorization hn0]
    refine (Finset.prod_dvd_prod_of_dvd _ (fun p => p ^ N) fun p hp => ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_)
    -- each exponent is below N, so each prime power divides q^N,
    · have := Nat.factorization_lt p hn0
      exact pow_dvd_pow p (by omega)
    -- and each prime factor of n is at most N, so it is an active wheel.
    · obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
      have := Nat.le_of_dvd (by omega) hpn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩
  -- the reciprocal sum over the divisors is the divisor sum over the number
  have hrecip : ∑ d ∈ (∏ q ∈ active_primes (N + 1), q ^ N).divisors, (1 / (d : Real))
      = ((ArithmeticFunction.sigma 1 (∏ q ∈ active_primes (N + 1), q ^ N) : Nat) : Real)
          / ((∏ q ∈ active_primes (N + 1), q ^ N : Nat) : Real) := by
    -- Rewrite 1/d as (product / d) / product, and sum: (sum of divisors) / product.
    rw [← Nat.sum_div_divisors, ArithmeticFunction.sigma_one_apply, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    -- d divides the product and is not zero,
    have hdM := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : Real) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    have hM0' : ((∏ q ∈ active_primes (N + 1), q ^ N : Nat) : Real) ≠ 0 := by exact_mod_cast hM0
    -- so (product / d) is an honest division.
    rw [Nat.cast_div hdM hd0]
    field_simp
  -- the divisor sum is multiplicative over the prime powers
  have hsigma : ArithmeticFunction.sigma 1 (∏ q ∈ active_primes (N + 1), q ^ N)
      = ∏ q ∈ active_primes (N + 1), ∑ i ∈ Finset.range (N + 1), q ^ i := by
    -- The divisor-sum function multiplies over powers of different primes,
    rw [ArithmeticFunction.IsMultiplicative.map_prod (fun q => q ^ N)
      ArithmeticFunction.isMultiplicative_sigma _
      (fun x hx y hy hxy => ((Nat.coprime_primes (hS x hx) (hS y hy)).mpr hxy).pow N N)]
    refine Finset.prod_congr rfl (fun q hq => ?_)
    -- and for one prime power it is the geometric sum 1 + q + ... + q^N.
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_prime_pow (hS q hq)]
  -- Chain the steps:
  calc ∑ n ∈ Finset.Icc 1 N, (1 / (n : Real))
      -- the harmonic sum is at most the sum of 1/d over all divisors (more terms, all positive);
      ≤ ∑ d ∈ (∏ q ∈ active_primes (N + 1), q ^ N).divisors, (1 / (d : Real)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    -- that sum is the product over the wheels of (geometric sum / q^N);
    _ = ∏ q ∈ active_primes (N + 1),
          ((∑ i ∈ Finset.range (N + 1), (q : Real) ^ i) / (q : Real) ^ N) := by
        rw [hrecip, hsigma, Finset.prod_div_distrib]
        push_cast
        rfl
    -- and each factor is at most q/(q − 1) (lemma above).
    _ ≤ ∏ q ∈ active_primes (N + 1), ((q : Real) / ((q : Real) - 1)) := by
        refine Finset.prod_le_prod₀ (fun q _ => by positivity) (fun q hq => ?_)
        exact geom_factor_le q N (hS q hq).two_le

/-- **Routine.**

The plain share is the product over the wheels of the wheel size minus 1
over the wheel size. -/
private theorem share_eq_prod (hgen : general_survivor_count) (limit : Nat) :
    ((wheel_survivors_gen {0} limit).card : Real) / (primorial_modulus limit : Real)
      = ∏ q ∈ active_primes limit, (((q : Real) - 1) / q) := by
  -- The single pattern covers one position on each wheel.
  have hw : ∀ q, w ({0} : Finset Nat) q = 1 := by intro q; simp [w]
  -- The survivor count is the product of (q − 1), the cycle is the product of q.
  rw [hgen {0} limit, primorial_modulus]
  simp only [hw]
  -- Divide the products factor by factor.
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun q hq => ?_)
  -- (q − 1) is an honest subtraction since q ≥ 1.
  rw [Nat.cast_sub (mem_active hq).1.one_le]
  simp

/-- **Step.**

The logarithm of the bound is at most the product of the wheel size over
the wheel size minus 1. -/
private theorem log_le_prod (limit : Nat) (hl : 2 ≤ limit) :
    Real.log limit ≤ ∏ q ∈ active_primes limit, ((q : Real) / ((q : Real) - 1)) := by
  -- Write the bound as N + 1.
  obtain ⟨N, rfl⟩ : ∃ N, limit = N + 1 := ⟨limit - 1, by omega⟩
  -- log(N + 1) is at most the N-th harmonic number (Mathlib).
  have h1 := log_add_one_le_harmonic N
  rw [harmonic_eq_sum_Icc] at h1
  push_cast at h1
  -- The harmonic number is at most the product (lemma above).
  have h2 := harmonic_le_prod N
  simp only [one_div] at h2
  push_cast
  -- Chain them.
  linarith

/-- **The survivor share is at most one over the logarithm**, as a step from
the survivor count. -/
theorem survivor_share_le_inv_log_step (hgen : general_survivor_count) :
    survivor_share_le_inv_log := by
  -- Take a bound from 2 on.
  intro limit hl
  -- Its log is positive.
  have hlog : 0 < Real.log limit := Real.log_pos (by exact_mod_cast (by omega : 1 < limit))
  -- log(bound) ≤ product of q/(q − 1) (lemma above).
  have hA := log_le_prod limit hl
  -- The two products, of (q − 1)/q and of q/(q − 1), multiply to 1:
  have hprod : (∏ q ∈ active_primes limit, (((q : Real) - 1) / q))
      * ∏ q ∈ active_primes limit, ((q : Real) / ((q : Real) - 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun q hq => ?_)
    -- each wheel is at least 2, so neither q nor q − 1 is zero.
    have h2 : (2 : Real) ≤ q := by exact_mod_cast (mem_active hq).1.two_le
    have h0 : (q : Real) ≠ 0 := by linarith
    have h1 : (q : Real) - 1 ≠ 0 := by linarith
    field_simp
  -- Rewrite the share as the product of (q − 1)/q.
  rw [share_eq_prod hgen limit]
  -- The product of q/(q − 1) is positive (it is at least a positive log),
  have hApos : 0 < ∏ q ∈ active_primes limit, ((q : Real) / ((q : Real) - 1)) := by linarith
  -- so the share is 1 over it,
  have hs : ∏ q ∈ active_primes limit, (((q : Real) - 1) / q)
      = 1 / ∏ q ∈ active_primes limit, ((q : Real) / ((q : Real) - 1)) := by
    field_simp
    linarith
  -- and 1 over a bigger number is smaller: share ≤ 1 / log(bound).
  rw [hs]
  exact one_div_le_one_div_of_le hlog hA

/-- **The twin share is at most twice the square of that**, as a step from the
two survivor counts. -/
theorem twin_share_le_two_inv_log_sq_step (htwin : twin_survivor_count)
    (hgen : general_survivor_count) : twin_share_le_two_inv_log_sq := by
  -- Take a bound from 2 on.
  intro limit hl
  -- The plain share is at most 1 / log(bound) (claim above),
  have hplain := survivor_share_le_inv_log_step hgen limit hl
  -- written as the product of (q − 1)/q,
  rw [share_eq_prod hgen limit] at hplain
  -- which is not negative.
  have hplain0 : 0 ≤ ∏ q ∈ active_primes limit, (((q : Real) - 1) / q) := by
    refine Finset.prod_nonneg (fun q hq => ?_)
    have h2 : (2 : Real) ≤ q := by exact_mod_cast (mem_active hq).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  -- the twin share, factor by factor
  -- The twin share as a product, factor by factor:
  have htw : ((wheel_survivors limit).card : Real) / (primorial_modulus limit : Real)
      = ∏ q ∈ active_primes limit, ((if q = 2 then (1 : Real) else (q : Real) - 2) / q) := by
    rw [htwin limit, primorial_modulus, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun q hq => ?_)
    -- 1/2 for the wheel of size 2,
    by_cases h : q = 2
    · simp [h]
    -- (q − 2)/q for the others.
    · have h3 : 2 ≤ q := (mem_active hq).1.two_le
      rw [if_neg h, if_neg h, Nat.cast_sub h3]
      simp
  -- Each factor is at most (2 for the wheel of size 2, else 1) times ((q − 1)/q)²:
  have hfac : ∀ q ∈ active_primes limit,
      (if q = 2 then (1 : Real) else (q : Real) - 2) / q
        ≤ (if q = 2 then (2 : Real) else 1) * (((q : Real) - 1) / q) ^ 2 := by
    intro q hq
    by_cases h : q = 2
    -- for q = 2, 1/2 ≤ 2 × 1/4;
    · subst h
      norm_num
    -- for q ≥ 3, (q − 2)/q ≤ (q − 1)²/q², since q(q − 2) ≤ (q − 1)².
    · have h3 : (3 : Real) ≤ q := by
        have := (mem_active hq).1.two_le
        exact_mod_cast (show 3 ≤ q by omega)
      rw [if_neg h, if_neg h, one_mul, div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
  -- Multiply the factor bounds (all factors are not negative).
  have hle := Finset.prod_le_prod₀ (fun q hq => by
      by_cases h : q = 2
      · subst h
        norm_num
      · have h3 : (3 : Real) ≤ q := by
          have := (mem_active hq).1.two_le
          exact_mod_cast (show 3 ≤ q by omega)
        rw [if_neg h]
        exact div_nonneg (by linarith) (by linarith)) hfac
  -- Split the right side: the 2 appears once (if the wheel of size 2 is active), times the square
  -- of the plain product.
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' (active_primes limit) 2 (fun _ => (2 : Real)),
    Finset.prod_pow] at hle
  -- That extra factor is at most 2,
  have htwo : (if 2 ∈ active_primes limit then (2 : Real) else 1) ≤ 2 := by
    split_ifs <;> norm_num
  -- and the square of the plain product is at most (1 / log(bound))².
  have hsq : (∏ q ∈ active_primes limit, (((q : Real) - 1) / q)) ^ 2 ≤ (1 / Real.log limit) ^ 2 :=
    pow_le_pow_left₀ hplain0 hplain 2
  have hsq0 : 0 ≤ (∏ q ∈ active_primes limit, (((q : Real) - 1) / q)) ^ 2 := by positivity
  -- Combine.
  rw [htw]
  nlinarith

end RNS.ShareBounds
