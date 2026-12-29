/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.NumberTheory.SumPrimeReciprocals    -- `Nat.Primes.summable_rpow`
import Mathlib.Analysis.SpecialFunctions.Log.Summable  -- `multipliable_one_add_of_summable`
import Mathlib.Analysis.SpecialFunctions.Pow.Real      -- `Real.rpow_neg`, `Real.rpow_natCast`
import Mathlib.Analysis.Normed.Group.InfiniteSum       -- `Summable.of_norm_bounded_eventually`
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push                             -- `push Not`
import RNSNetwork.Nodes.SurvivorCount.Conclusions
import RNSNetwork.Nodes.SingularSeries.Conclusions
import RNSSolutions.Shared.WheelFacts

/-!
# Proofs for SingularSeries

Imports claims only, never other nodes' proofs. Three of the four
conclusions rest on no other node and are proved outright here. The fourth,
`local_density_factorization`, is proved as a step from the claim
`SurvivorCount.general_survivor_count`, taken as the hypothesis `h_gen`;
`RNSSolutions/Assemble.lean` plugs in the finished proof.

Idea: once a wheel exceeds every offset, its factor differs from 1 by at most a
constant over the wheel size squared, so the differences have a finite sum and
the product converges. For an admissible pattern every factor is positive, and
the product is e to the sum of their logarithms, so it is positive.

Adapted from the `HardyLittlewood` repository and `rns_sieve_6.lean`, Part B.
-/

namespace RNS.SingularSeries

open RNS.WheelFacts

/-- **Step.** For an admissible pattern, every correction factor is positive. -/
private theorem singular_series_factor_pos (T : Finset Nat) (hT : is_admissible T)
    (p : Nat) (hp : p.Prime) : 0 < singular_series_factor T p := by
  -- The factor is p^(k−1) (p − covered) / (p − 1)^k.
  unfold singular_series_factor
  -- Admissible means covered < p,
  have hw : w T p < p := hT p hp
  have hwR : (w T p : Real) < (p : Real) := by exact_mod_cast hw
  -- and p is at least 2,
  have hp2 : (2 : Real) ≤ (p : Real) := by exact_mod_cast hp.two_le
  -- so p − covered > 0,
  have hnum_pos : 0 < (p : Real) - w T p := by linarith
  -- p^(k−1) > 0,
  have hpow_pos : 0 < (p : Real) ^ (T.card - 1) := by
    have : (0 : Real) < (p : Real) := by linarith
    positivity
  -- and (p − 1)^k > 0.
  have hden_pos : 0 < ((p : Real) - 1) ^ T.card := by
    have : (0 : Real) < (p : Real) - 1 := by linarith
    positivity
  -- A quotient of positives is positive.
  exact div_pos (mul_pos hpow_pos hnum_pos) hden_pos

/-- **Routine.**

The gap between (p − 1)^k and p^(k−1) (p − k), for k = m + 2, is at most
(k − 1) k / 2 times p^(k−2). -/
private lemma poly_gap_bound (p : ℝ) (hp1 : 1 ≤ p) :
    ∀ m : ℕ,
      |(p - 1) ^ (m + 2) - p ^ (m + 1) * (p - ((m : ℝ) + 2))|
        ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 * p ^ m := by
  -- Build up m.
  intro m
  induction m with
  -- m = 0: (p − 1)² − p (p − 2) = 1, within the bound 1.
  | zero =>
    push_cast
    have heq : (p - 1) ^ (0 + 2) - p ^ (0 + 1) * (p - (0 + 2)) = 1 := by ring
    rw [heq]
    norm_num
  -- m + 1: the new gap is (m + 2) p^(m+1) plus (p − 1) times the old gap,
  | succ n ih =>
    push_cast
    have hrec :
        (p - 1) ^ (n + 1 + 2) - p ^ (n + 1 + 1) * (p - ((n : ℝ) + 1 + 2))
          = ((n : ℝ) + 2) * p ^ (n + 1)
            + (p - 1) * ((p - 1) ^ (n + 2) - p ^ (n + 1) * (p - ((n : ℝ) + 2))) := by
      ring
    rw [hrec]
    -- with p − 1 ≥ 0,
    have hpm1 : (0 : ℝ) ≤ p - 1 := by linarith
    -- and the old gap bounded on both sides by induction,
    obtain ⟨hipbL, hipbR⟩ := abs_le.mp ih
    have hmulR := mul_le_mul_of_nonneg_left hipbR hpm1
    have hmulL := mul_le_mul_of_nonneg_left hipbL hpm1
    -- p − 1 ≤ p,
    have hp1p : p - 1 ≤ p := by linarith
    have hbound_nonneg : (0:ℝ) ≤ ((n:ℝ)+1)*((n:ℝ)+2)/2 * p^n := by positivity
    have hAnonneg : (0:ℝ) ≤ ((n:ℝ)+2) * p^(n+1) := by positivity
    -- and the new bound is (m + 2) p^(m+1) + p × (old bound).
    have htarget_eq : ((n:ℝ)+1+1)*((n:ℝ)+1+2)/2 * p^(n+1)
        = ((n:ℝ)+2)*p^(n+1) + p * (((n:ℝ)+1)*((n:ℝ)+2)/2*p^n) := by ring
    rw [abs_le]
    constructor <;> nlinarith [hmulR, hmulL, hp1p, hbound_nonneg, hAnonneg, htarget_eq]

/-- **Step.**

For `k ≥ 2`, the gap between `(p − 1)^k` and `p^(k−1) (p − k)`, divided by `(p − 1)^k`, is at most
`k (k − 1) 2^(k−1)` over `p²`. -/
private theorem abs_poly_gap_div_le (p : ℝ) (hp : 2 ≤ p) (k : ℕ) (hk : 2 ≤ k) :
    |(p - 1) ^ k - p ^ (k - 1) * (p - k)| / (p - 1) ^ k
      ≤ (k : ℝ) * ((k : ℝ) - 1) * 2 ^ (k - 1) / p ^ 2 := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp2pos : 0 < p ^ 2 := pow_pos (by linarith) 2
  have hden_pos : 0 < (p - 1) ^ k := pow_pos (by linarith) k
  -- Half of k (k − 1) is not negative.
  have hcoef : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  -- Write k = m + 2.
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  -- The polynomial gap is at most (m + 1)(m + 2)/2 × p^m (lemma above).
  have hgap := poly_gap_bound p (by linarith) m
  -- p^k ≤ 2^k (p − 1)^k, since p ≤ 2(p − 1).
  have hpk : p ^ (m + 2) ≤ 2 ^ (m + 2) * (p - 1) ^ (m + 2) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) (m + 2)
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by norm_num
  rw [hcast] at hcoef
  rw [show m + 2 - 1 = m + 1 from rfl, hcast]
  -- Cross-multiply: gap × p² ≤ (k (k − 1)/2) p^k ≤ C (p − 1)^k.
  rw [div_le_div_iff₀ hden_pos hp2pos]
  calc |(p - 1) ^ (m + 2) - p ^ (m + 1) * (p - ((m : ℝ) + 2))| * p ^ 2
      ≤ (((m : ℝ) + 1) * ((m : ℝ) + 2) / 2 * p ^ m) * p ^ 2 :=
        mul_le_mul_of_nonneg_right hgap hp2pos.le
    _ = ((m : ℝ) + 2) * ((m : ℝ) + 2 - 1) / 2 * p ^ (m + 2) := by ring
    _ ≤ ((m : ℝ) + 2) * ((m : ℝ) + 2 - 1) / 2 * (2 ^ (m + 2) * (p - 1) ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left hpk hcoef
    _ = ((m : ℝ) + 2) * ((m : ℝ) + 2 - 1) * 2 ^ (m + 1) * (p - 1) ^ (m + 2) := by ring

/-- **Key.**

**Key convergence estimate.** Once `p` exceeds every offset in `T`
(so `w T p = T.card` exactly, by `w_eq_card_of_lt`), the correction factor's
deviation from 1 shrinks like `O(1/p^2)` — fast enough for the sum over
all primes to converge. -/
private theorem abs_singular_series_delta_le (T : Finset Nat) (hk : 1 ≤ T.card) :
    ∃ C : Real, 0 ≤ C ∧ ∀ p : Nat, p.Prime → (∀ t ∈ T, t < p) →
      |singular_series_delta T p| ≤ C / (p : Real) ^ 2 := by
  -- Let k be the number of offsets.
  set k := T.card with hkdef
  have hkR1 : (1 : Real) ≤ (k : Real) := by exact_mod_cast hk
  -- The constant C = k (k − 1) 2^(k−1) is not negative.
  have hC_nonneg : 0 ≤ (k:Real) * ((k:Real) - 1) * 2 ^ (k - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  refine ⟨(k : Real) * ((k : Real) - 1) * 2 ^ (k - 1), hC_nonneg, ?_⟩
  -- Take a prime p above every offset.
  intro p hp hp_gt
  -- p is at least 2, so p − 1 is positive.
  have hpR2 : (2 : Real) ≤ (p : Real) := by exact_mod_cast hp.two_le
  have hpm1 : (p : Real) - 1 ≠ 0 := by linarith
  have hden_pos : (0 : Real) < ((p : Real) - 1) ^ k := pow_pos (by linarith) k
  -- The pattern covers exactly k positions.
  have hw : w T p = k := w_eq_card_of_lt T p hp_gt
  -- So the difference from 1 is −((p − 1)^k − p^(k−1)(p − k)) / (p − 1)^k.
  have hδ_eq : singular_series_delta T p
      = -(((p:Real) - 1) ^ k - (p:Real) ^ (k - 1) * ((p:Real) - k)) / ((p:Real) - 1) ^ k := by
    unfold singular_series_delta singular_series_factor
    rw [← hkdef, hw]
    field_simp
    ring
  -- If k = 1 the difference is 0.
  by_cases hk1 : k = 1
  · have hδ0 : singular_series_delta T p = 0 := by
      rw [hδ_eq, hk1]
      norm_num
    rw [hδ0, abs_zero]
    exact div_nonneg hC_nonneg (sq_nonneg _)
  -- Otherwise k ≥ 2, and the estimate above applies.
  · rw [hδ_eq, abs_div, abs_neg, abs_of_pos hden_pos]
    exact abs_poly_gap_div_le p hpR2 k (by omega)

/-- **Step.**

`∑ ‖δ(p)‖` over all primes converges. Requires `T` nonempty (`hk`),
matching `abs_singular_series_delta_le`'s hypothesis. -/
private theorem delta_summable (T : Finset Nat) (hk : 1 ≤ T.card) :
    Summable (fun p : Nat.Primes => ‖singular_series_delta T p‖) := by
  -- The differences are at most C/p² from the point where p exceeds every offset.
  obtain ⟨C, hC_nonneg, hC⟩ := abs_singular_series_delta_le T hk
  -- The sum of p^(−2) over primes converges,
  have hrpow : Summable (fun p : Nat.Primes => (p:ℝ) ^ (-2:ℝ)) :=
    Nat.Primes.summable_rpow.mpr (by norm_num)
  -- and p^(−2) = 1/p².
  have hconv : ∀ p : Nat.Primes, (p:ℝ) ^ (-2:ℝ) = 1 / (p:ℝ) ^ 2 := by
    intro p
    have hp_pos : (0:ℝ) < (p:ℝ) := by exact_mod_cast p.2.pos
    have step1 : (p:ℝ) ^ (-2:ℝ) = ((p:ℝ) ^ (2:ℝ))⁻¹ := by
      rw [show (-2:ℝ) = -(2:ℝ) by ring, Real.rpow_neg hp_pos.le]
    have step2 : (p:ℝ) ^ (2:ℝ) = (p:ℝ) ^ 2 := by
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [step1, step2, inv_eq_one_div]
  -- So the sum of C/p² over primes converges.
  have hg : Summable (fun p : Nat.Primes => C / (p:ℝ) ^ 2) := by
    have hmul : Summable (fun p : Nat.Primes => C * (p:ℝ) ^ (-2:ℝ)) := hrpow.mul_left C
    have heq : (fun p : Nat.Primes => C * (p:ℝ) ^ (-2:ℝ))
        = (fun p : Nat.Primes => C / (p:ℝ) ^ 2) := by
      funext p
      rw [hconv p, mul_one_div]
    rwa [heq] at hmul
  -- Only finitely many primes fail to exceed every offset (they are at most the largest offset).
  have hfin : {p : Nat.Primes | ¬ ∀ t ∈ T, t < (p:ℕ)}.Finite := by
    have hinj : Function.Injective (fun p : Nat.Primes => (p:ℕ)) := by
      intro p q h
      exact Subtype.ext h
    have hpre : ((fun p : Nat.Primes => (p:ℕ)) ⁻¹' (Set.Iic (T.sup id))).Finite :=
      (Set.finite_Iic (T.sup id)).preimage hinj.injOn
    refine hpre.subset ?_
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    have hp' := hp
    push Not at hp'
    obtain ⟨t, htT, hnlt⟩ := hp'
    have ht_le : t ≤ T.sup id := by simpa using Finset.le_sup (f := id) htT
    simp only [Set.mem_preimage, Set.mem_Iic]
    omega
  -- So the sizes of the differences are eventually bounded by a convergent series, and converge
  -- too.
  apply Summable.of_norm_bounded_eventually hg
  rw [Filter.eventually_cofinite]
  apply hfin.subset
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp ⊢
  intro hp_gt
  apply hp
  rw [norm_norm]
  exact hC (p:ℕ) p.2 hp_gt

/-- **Step.** The infinite product defining the singular series converges. -/
private theorem multipliable_aux (T : Finset Nat) (hk : 1 ≤ T.card) :
    Multipliable (fun p : Nat.Primes => singular_series_factor T p) := by
  -- A product of (1 + δ) converges when the δ's are absolutely summable,
  have hM : Multipliable (fun p : Nat.Primes => 1 + singular_series_delta T p) :=
    multipliable_one_add_of_summable (delta_summable T hk)
  -- and each factor is 1 + δ.
  have heq : (fun p : Nat.Primes => singular_series_factor T p)
      = (fun p : Nat.Primes => 1 + singular_series_delta T p) := by
    funext p
    exact singular_series_factor_eq_one_add T p
  rw [heq]
  exact hM

/-- **Key.**

`hardy_littlewood_constant T` is strictly positive for admissible `T`. -/
private theorem constant_pos_aux (T : Finset Nat) (hT : is_admissible T)
    (hk : 1 ≤ T.card) : 0 < hardy_littlewood_constant T := by
  -- The logarithms of the factors have a finite sum, since the differences from 1 do,
  have hlog : Summable fun p : Nat.Primes => Real.log (singular_series_factor T p) :=
    (Real.summable_log_one_add_of_summable (delta_summable T hk).of_norm).congr
      fun p => by rw [singular_series_factor_eq_one_add]
  -- so the product of the factors, all positive, is e to that sum, which is positive.
  rw [hardy_littlewood_constant,
    ← Real.rexp_tsum_eq_tprod
      (fun p : Nat.Primes => singular_series_factor_pos T hT p p.2) hlog]
  exact Real.exp_pos _

/-! ## The conclusions that rest on no other node -/

/-- The claim `abs_singular_series_factor_sub_one_le`. -/
theorem abs_singular_series_factor_sub_one_le_holds : abs_singular_series_factor_sub_one_le := by
  unfold abs_singular_series_factor_sub_one_le
  intro T hk
  -- It is the key lemma, with the difference written out.
  obtain ⟨C, hC_nonneg, hC⟩ := abs_singular_series_delta_le T hk
  refine ⟨C, hC_nonneg, fun p hp hp_gt => ?_⟩
  have h := hC p hp hp_gt
  unfold singular_series_delta at h
  exact h

/-- The claim `factor_multipliable`. -/
theorem factor_multipliable_holds : factor_multipliable := by
  unfold factor_multipliable
  exact multipliable_aux

/-- The claim `hardy_littlewood_constant_pos`. -/
theorem hardy_littlewood_constant_pos_holds : hardy_littlewood_constant_pos := by
  unfold hardy_littlewood_constant_pos
  exact constant_pos_aux

/-! ## Local density, as a step from `SurvivorCount` -/

/-- **Routine.** Each wheel's survivor share (q − covered)/q equals its singular-series factor
times (1 − 1/q)^k. -/
private theorem local_density_factor_eq (T : Finset Nat) (hk : 1 ≤ T.card) (q : Nat)
    (hq : q.Prime) :
    ((q : Real) - w T q) / (q : Real)
      = singular_series_factor T q * (1 - 1 / (q : Real)) ^ T.card := by
  -- Write out the factor.
  unfold singular_series_factor
  set k := T.card with hkdef
  -- q is at least 2, so q − 1 and q are not zero.
  have hqR2 : (2 : Real) ≤ (q : Real) := by exact_mod_cast hq.two_le
  have hq1 : (q : Real) - 1 ≠ 0 := by linarith
  have hqne : (q : Real) ≠ 0 := by linarith
  -- Write k = m + 1.
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hexp : m + 1 - 1 = m := by omega
  -- 1 − 1/q = (q − 1)/q.
  have h1 : (1 - 1 / (q : Real)) = ((q : Real) - 1) / (q : Real) := by field_simp
  -- Clear denominators.
  rw [h1, div_pow, hm, hexp]
  field_simp
  ring

/-- **Step:** the whole-cycle survivor count implies the local-density
factorization. -/
theorem local_density_factorization_step
    (h_gen : RNS.SurvivorCount.general_survivor_count) : local_density_factorization := by
  unfold local_density_factorization
  -- Take a pattern and a limit.
  intro T limit hk
  -- The survivor count is the product of (q − covered).
  rw [h_gen T limit]
  -- Its cast to real numbers is the product of the real differences (covered ≤ q
  -- on every wheel).
  have hcast_num : ((∏ q ∈ active_primes limit, (q - w T q) : ℕ) : Real)
      = ∏ q ∈ active_primes limit, ((q : Real) - w T q) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro q hq
    exact Nat.cast_sub (w_le T (prime_of_mem_active_primes hq).pos)
  -- The cycle is the product of the wheels.
  have hcast_den : (primorial_modulus limit : Real) = ∏ q ∈ active_primes limit, (q : Real) := by
    unfold primorial_modulus
    rw [Nat.cast_prod]
    simp
  -- Divide wheel by wheel and split each ratio as factor × (1 − 1/q)^k (lemma above).
  rw [hcast_num, hcast_den, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  exact local_density_factor_eq T hk q (prime_of_mem_active_primes hq)

end RNS.SingularSeries

#print axioms RNS.SingularSeries.abs_singular_series_factor_sub_one_le_holds
#print axioms RNS.SingularSeries.factor_multipliable_holds
#print axioms RNS.SingularSeries.hardy_littlewood_constant_pos_holds
#print axioms RNS.SingularSeries.local_density_factorization_step
