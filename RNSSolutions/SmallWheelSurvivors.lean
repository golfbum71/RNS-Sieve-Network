/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunPureSieve.Conclusions
import RNSNetwork.Nodes.MertensThird.Conclusions
import RNSNetwork.Nodes.SmallWheelSurvivors.Conclusions
import Mathlib

/-!
# Proofs for SmallWheelSurvivors

Imports claims only, never other nodes' proofs. Both claims are steps:
`legendre_error` takes `BrunPureSieve.legendre_exact`, and
`small_wheel_survivors` takes `legendre_error` and `MertensThird.mertens_third_limit`,
joined in `RNSSolutions/Assemble.lean`.

Idea. Expand the share as a sum over sets of wheels (`Finset.prod_add`): the
same sum as Legendre's, without rounding down; each rounding loses less than
one, and there are 2 to the number of wheels sets. With the wheels up to
`log x` there are at most `log x + 1` of them, so the error is at most
`2 · x ^ log 2`; times `log log x / x` that tends to 0 (a logarithm is small
next to any positive power). What is left is the share times `log log x`,
which tends to e to minus Euler's constant by Mertens' third theorem at
`log x`.
-/

namespace RNS.SmallWheelSurvivors

open Filter Topology

/-- **Routine.**

Rounding `N / d` down loses less than one. -/
private theorem nat_div_err (N d : ℕ) (hd : 0 < d) :
    |((N / d : ℕ) : ℝ) - (N : ℝ) / d| ≤ 1 := by
  -- d is positive.
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  -- Rounding down never goes up.
  have h1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
  -- N = d × (N / d) + (remainder).
  have e : (N : ℝ) = d * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod N d).symm
  -- The remainder is below d,
  have hr : ((N % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt N hd
  -- so N / d (exactly) is less than the rounded-down value plus 1.
  have h2 : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdR]
    linarith
  -- So the rounding error is between −1 and 1.
  rw [abs_le]
  constructor <;> linarith

/-- **Routine.**

The share as a signed sum over the sets of wheels. -/
private theorem share_expand (W : Finset ℕ) (N : ℕ) :
    (N : ℝ) * ∏ p ∈ W, (1 - 1 / (p : ℝ)) =
      ∑ D ∈ W.powerset, (-1 : ℝ) ^ D.card * ((N : ℝ) / ((D.prod id : ℕ) : ℝ)) := by
  -- Write each factor (1 − 1/p) as (−1/p) + 1.
  have hp : ∏ p ∈ W, (1 - 1 / (p : ℝ)) = ∏ p ∈ W, (-(1 / (p : ℝ)) + 1) :=
    Finset.prod_congr rfl (fun p _ => by ring)
  -- Multiply out: one term per set of wheels.
  rw [hp, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  -- Each term is (−1)^(size) × N / (product of the set).
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Nat.cast_prod, Finset.prod_div_distrib,
    Finset.prod_const_one]
  simp only [id]
  ring

/-- The claim `legendre_error`, from `BrunPureSieve.legendre_exact` (the full signed sum is exact). -/
theorem legendre_error_step (h : RNS.BrunPureSieve.legendre_exact) : legendre_error := by
  -- Take the wheels and N.
  intro W N hW
  -- The full signed sum (no truncation) counts the survivors exactly.
  have hS := h W N W.card hW le_rfl
  -- Truncating at "all sets" keeps every set.
  have hfilter : W.powerset.filter (fun D => D.card ≤ W.card) = W.powerset :=
    Finset.filter_true_of_mem (fun D hD => Finset.card_le_card (Finset.mem_powerset.mp hD))
  unfold RNS.BrunPureSieve.truncated_count at hS
  rw [hfilter] at hS
  -- So the survivor count is the signed sum of the rounded-down quotients, as real numbers.
  have hSR : ((survivors_upto W N).card : ℝ) =
      ∑ D ∈ W.powerset, (-1 : ℝ) ^ D.card * ((N / D.prod id : ℕ) : ℝ) := by
    have := congrArg (Int.cast : ℤ → ℝ) hS
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast] at this
    exact this
  -- Write the share as the signed sum of the exact quotients, and subtract term by term.
  rw [hSR, share_expand, ← Finset.sum_sub_distrib]
  -- The size of a sum is at most the sum of the sizes,
  calc |∑ D ∈ W.powerset, ((-1 : ℝ) ^ D.card * ((N / D.prod id : ℕ) : ℝ) -
          (-1 : ℝ) ^ D.card * ((N : ℝ) / ((D.prod id : ℕ) : ℝ)))|
      ≤ ∑ D ∈ W.powerset, |(-1 : ℝ) ^ D.card * ((N / D.prod id : ℕ) : ℝ) -
          (-1 : ℝ) ^ D.card * ((N : ℝ) / ((D.prod id : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    -- and each term's size is at most 1:
    _ ≤ ∑ D ∈ W.powerset, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro D hD
        have hDW := Finset.mem_powerset.mp hD
        -- the product of the set is positive,
        have hd : 0 < D.prod id := Finset.prod_pos (fun p hp => (hW p (hDW hp)).pos)
        -- the sign has size 1,
        rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        -- and rounding loses at most 1 (lemma above).
        exact nat_div_err N _ hd
    -- There are 2^(number of wheels) sets.
    _ = 2 ^ W.card := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one]
        norm_num

/-- **Step.**

At most `log x + 1` wheels up to `log x`, so 2 to their number is at most
`2 · x ^ log 2`. -/
private theorem two_pow_card_le {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ (active_primes (⌊Real.log x⌋₊ + 1)).card ≤ 2 * x ^ Real.log 2 := by
  -- log x is not negative.
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  -- There are at most (whole part of log x) + 1 wheels below that cut-off.
  have hcard : (active_primes (⌊Real.log x⌋₊ + 1)).card ≤ ⌊Real.log x⌋₊ + 1 := by
    unfold active_primes
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  -- So 2^(number of wheels) ≤ 2^(whole part of log x + 1)
  calc (2 : ℝ) ^ (active_primes (⌊Real.log x⌋₊ + 1)).card ≤ (2 : ℝ) ^ (⌊Real.log x⌋₊ + 1) :=
        pow_le_pow_right₀ (by norm_num) hcard
    -- = 2 × 2^(whole part of log x)
    _ = 2 * (2 : ℝ) ^ ((⌊Real.log x⌋₊ : ℕ) : ℝ) := by rw [pow_succ, Real.rpow_natCast]; ring
    -- ≤ 2 × 2^(log x)
    _ ≤ 2 * (2 : ℝ) ^ Real.log x := by
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (Nat.floor_le hlog)
        linarith
    -- = 2 × x^(log 2).
    _ = 2 * x ^ Real.log 2 := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos (by linarith : (0 : ℝ) < x), mul_comm (Real.log 2)]

/-- The claim `small_wheel_survivors`, from `legendre_error` and Mertens' third theorem
(`MertensThird.mertens_third_limit`). -/
theorem small_wheel_survivors_step (hle : legendre_error)
    (hm : RNS.MertensThird.mertens_third_limit) :
    small_wheel_survivors := by
  -- Write the claim and Mertens' theorem as limits.
  unfold small_wheel_survivors
  unfold RNS.MertensThird.mertens_third_limit at hm
  -- log x grows without bound,
  have hy : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- so Mertens at log x: (share at log x) × log log x tends to e^(−γ).
  have hV := hm.comp hy
  -- 1 − log 2 is positive (log 2 is about 0.693).
  have hδ : 0 < 1 - Real.log 2 := by
    have := Real.log_two_lt_d9
    linarith
  -- 2 × log x / x^(1 − log 2) tends to 0 (a log grows slower than any power).
  have ha : Tendsto (fun x : ℕ => 2 * (Real.log (x : ℝ) / (x : ℝ) ^ (1 - Real.log 2)))
      atTop (𝓝 0) := by
    have h0 := ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
    have := h0.const_mul 2
    rw [mul_zero] at this
    exact this
  -- The error term (true count − x × share) × log log x / x tends to 0:
  have hE : Tendsto (fun x : ℕ =>
      (((survivors_upto (active_primes (⌊Real.log x⌋₊ + 1)) x).card : ℝ) -
        (x : ℝ) * RNS.MertensThird.survivor_share (Real.log x)) * Real.log (Real.log x) / x)
      atTop (𝓝 0) := by
    -- squeeze it under 2 log x / x^(1 − log 2), from x = 3 on.
    refine squeeze_zero_norm' ?_ ha
    filter_upwards [eventually_ge_atTop 3] with x hx
    -- x is at least 3, so positive,
    have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
    have hxpos : (0 : ℝ) < x := by linarith
    -- and log x is at least 1 (since e < 3).
    have hlogx : 1 ≤ Real.log x := by
      have he := Real.exp_one_lt_d9
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) (by linarith)
    -- So log log x is not negative ...
    have hll0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlogx
    -- ... and is at most log x.
    have hll : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    -- Legendre's error is at most 2^(number of wheels),
    have herr := hle (active_primes (⌊Real.log x⌋₊ + 1)) x
      (fun q hq => (Finset.mem_filter.mp hq).2)
    -- which is at most 2 x^(log 2).
    have hpow := two_pow_card_le (x := (x : ℝ)) (by linarith)
    -- x^(log 2) is positive.
    have hxl : 0 < (x : ℝ) ^ Real.log 2 := Real.rpow_pos_of_pos hxpos _
    unfold RNS.MertensThird.survivor_share
    -- Chain: the error's size × log log x / x
    calc ‖(((survivors_upto (active_primes (⌊Real.log x⌋₊ + 1)) x).card : ℝ) -
            (x : ℝ) * ∏ p ∈ active_primes (⌊Real.log x⌋₊ + 1), (1 - 1 / (p : ℝ))) *
            Real.log (Real.log x) / x‖
        = |((survivors_upto (active_primes (⌊Real.log x⌋₊ + 1)) x).card : ℝ) -
            (x : ℝ) * ∏ p ∈ active_primes (⌊Real.log x⌋₊ + 1), (1 - 1 / (p : ℝ))| *
            Real.log (Real.log x) / x := by
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hll0, abs_of_pos hxpos]
      -- ≤ 2^(number of wheels) × log x / x
      _ ≤ (2 : ℝ) ^ (active_primes (⌊Real.log x⌋₊ + 1)).card * Real.log x / x :=
          div_le_div_of_nonneg_right (mul_le_mul herr hll hll0 (by positivity)) hxpos.le
      -- ≤ 2 x^(log 2) × log x / x
      _ ≤ 2 * (x : ℝ) ^ Real.log 2 * Real.log x / x :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by linarith)) hxpos.le
      -- = 2 log x / x^(1 − log 2).
      _ = 2 * (Real.log (x : ℝ) / (x : ℝ) ^ (1 - Real.log 2)) := by
          rw [Real.rpow_sub hxpos, Real.rpow_one]
          field_simp
  -- Add the error term (→ 0) and the Mertens term (→ e^(−γ)).
  have hsum := hE.add hV
  rw [zero_add] at hsum
  -- Their sum is the claim's expression, once x is at least 1.
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  show (((survivors_upto (active_primes (⌊Real.log x⌋₊ + 1)) x).card : ℝ) -
        (x : ℝ) * RNS.MertensThird.survivor_share (Real.log x)) * Real.log (Real.log x) / x +
      RNS.MertensThird.survivor_share (Real.log x) * Real.log (Real.log x) =
    ((survivors_upto (active_primes (⌊Real.log x⌋₊ + 1)) x).card : ℝ) *
      Real.log (Real.log x) / x
  first | (field_simp; ring) | field_simp

#print axioms RNS.SmallWheelSurvivors.legendre_error_step
#print axioms RNS.SmallWheelSurvivors.small_wheel_survivors_step

end RNS.SmallWheelSurvivors
