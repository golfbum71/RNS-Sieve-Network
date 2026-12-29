/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.NumberTheory.EulerProduct.Basic  -- the sum over smooth numbers as a product
import Mathlib.NumberTheory.Harmonic.Bounds     -- `log_add_one_le_harmonic`
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import RNSNetwork.Nodes.SurvivorCount.Conclusions
import RNSNetwork.Nodes.ShareBounds.Conclusions
import RNSSolutions.Shared.ShareFacts

/-!
# Proofs for ShareBounds

Imports claims only, never other nodes' proofs. Both claims are proved as
steps from `SurvivorCount`'s `general_survivor_count` and
`twin_survivor_count`, taken as named hypotheses; `RNSSolutions/Assemble.lean`
plugs in the finished proofs.

The harmonic step: every number from 1 to `N` has only primes up to `N` in it,
so the harmonic sum up to `N` is part of the sum of the reciprocals of all such
numbers. Mathlib's Euler product gives that whole sum: it is the product, over
the primes up to `N`, of the prime over the prime minus 1.
-/

namespace RNS.ShareBounds

open RNS.SurvivorCount RNS.WheelFacts RNS.ShareFacts

/-- **Routine.** One over a whole number, as a function that turns products into products. -/
private noncomputable def recip : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp only [Nat.cast_one, inv_one]
  map_mul' a b := by simp only [Nat.cast_mul, mul_inv]

/-- **Routine.** What `recip` does to a number. -/
private theorem recip_apply (n : ℕ) : recip n = (n : ℝ)⁻¹ := rfl

/-- **Key.**

**The harmonic sum up to `N` is at most the product, over the primes up to
`N`, of the prime over the prime minus 1.** -/
private theorem harmonic_le_prod (N : Nat) :
    ∑ n ∈ Finset.Icc 1 N, (1 / (n : Real))
      ≤ ∏ q ∈ active_primes (N + 1), ((q : Real) / ((q : Real) - 1)) := by
  -- One over a prime is below 1,
  have hnorm : ∀ {p : ℕ}, p.Prime → ‖recip p‖ < 1 := fun {p} hp => by
    rw [recip_apply, norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  -- so the reciprocals of all numbers built from the primes up to N add up to the product, over
  -- those primes, of 1/(1 − 1/p) (Mathlib's Euler product).
  have hsum : HasSum ((Nat.smoothNumbers (N + 1)).indicator recip)
      (∏ p ∈ Nat.primesBelow (N + 1), (1 - recip p)⁻¹) :=
    hasSum_subtype_iff_indicator.1
      (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hnorm (N + 1)).2
  calc ∑ n ∈ Finset.Icc 1 N, (1 / (n : Real))
      -- Each number from 1 to N is built from those primes,
      = ∑ n ∈ Finset.Icc 1 N, (Nat.smoothNumbers (N + 1)).indicator recip n := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (by omega) (by omega)), recip_apply,
          one_div]
    -- so the harmonic sum is part of that whole sum, whose terms are not negative.
    _ ≤ ∏ p ∈ Nat.primesBelow (N + 1), (1 - recip p)⁻¹ := by
        refine sum_le_hasSum _ (fun n _ => Set.indicator_nonneg (fun m _ => ?_) n) hsum
        rw [recip_apply]
        positivity
    -- And 1/(1 − 1/q) = q/(q − 1).
    _ = ∏ q ∈ active_primes (N + 1), ((q : Real) / ((q : Real) - 1)) := by
        have hset : Nat.primesBelow (N + 1) = active_primes (N + 1) := by
          ext p
          rw [Nat.mem_primesBelow, mem_active_primes]
        rw [hset]
        refine Finset.prod_congr rfl (fun q hq => ?_)
        have hq0 : (q : Real) ≠ 0 := by
          exact_mod_cast (prime_of_mem_active_primes hq).ne_zero
        have hq1 : 1 - (q : Real)⁻¹ = ((q : Real) - 1) / q := by field_simp
        rw [recip_apply, hq1, inv_div]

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
    have h2 : (2 : Real) ≤ q := by exact_mod_cast (prime_of_mem_active_primes hq).two_le
    have h0 : (q : Real) ≠ 0 := by linarith
    have h1 : (q : Real) - 1 ≠ 0 := by linarith
    field_simp
  -- Rewrite the share as the product of (q − 1)/q.
  rw [share_eq_prod hgen limit]
  -- Since the two products multiply to 1, the share is 1 over the product of q/(q − 1),
  -- and 1 over a bigger number is smaller: share ≤ 1 / log(bound).
  rw [eq_one_div_of_mul_eq_one_left hprod]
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
    have h2 : (2 : Real) ≤ q := by exact_mod_cast (prime_of_mem_active_primes hq).two_le
    exact div_nonneg (by linarith) (by linarith)
  -- The twin share as a product, factor by factor:
  have htw : ((wheel_survivors limit).card : Real) / (primorial_modulus limit : Real)
      = ∏ q ∈ active_primes limit, ((if q = 2 then (1 : Real) else (q : Real) - 2) / q) := by
    rw [htwin limit, primorial_modulus, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun q hq => ?_)
    -- 1/2 for the wheel of size 2,
    by_cases h : q = 2
    · simp [h]
    -- (q − 2)/q for the others.
    · have h3 : 2 ≤ q := (prime_of_mem_active_primes hq).two_le
      rw [if_neg h, if_neg h, Nat.cast_sub h3]
      simp
  -- A wheel other than 2 is at least 3.
  have hthree : ∀ q ∈ active_primes limit, q ≠ 2 → (3 : Real) ≤ q := fun q hq h => by
    have := (prime_of_mem_active_primes hq).two_le
    exact_mod_cast (show 3 ≤ q by omega)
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
    · have h3 := hthree q hq h
      rw [if_neg h, if_neg h, one_mul, div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
  -- Multiply the factor bounds (all factors are not negative).
  have hle := Finset.prod_le_prod₀ (fun q hq => by
      by_cases h : q = 2
      · subst h
        norm_num
      · have h3 := hthree q hq h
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
  exact hle.trans (mul_le_mul htwo hsq hsq0 (by norm_num))

end RNS.ShareBounds
