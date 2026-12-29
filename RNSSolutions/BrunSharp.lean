/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunSharp.Conclusions
import RNSNetwork.Nodes.BrunAnalytic.Conclusions
import RNSNetwork.Nodes.BrunTruncation.Conclusions
import RNSNetwork.Nodes.MertensSecond.Conclusions
import RNSSolutions.Shared.BrunSieveFacts
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset -- `Finset.sum_powerset_insert`
import Mathlib.Algebra.BigOperators.Ring.Finset            -- `Finset.mul_sum`
import Mathlib.Algebra.Order.BigOperators.Ring.Finset      -- `Finset.prod_nonneg`
import Mathlib.Analysis.Complex.ExponentialBounds          -- `Real.exp_one_lt_d9`
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-!
# Proofs for BrunSharp

Imports claims, and the shared routine facts in `RNSSolutions.Shared.BrunSieveFacts`
(the twin shares, the sum over the sets of at most `t` wheels, and the exponential
form of the power bound, which `BrunAnalytic` uses too); never another node's proofs.

Idea. Let `ℓ` be the logarithm of `N` and `λ` the logarithm of `ℓ`, with `λ`
at least `22 + 2K` (`K` a whole number covering Mertens' constant). Put
`a = ℓ / (16 λ)`, take the wheels below `L`, the first whole number at least
`e` to the `a`, and stop at `2m`, with `m` the first whole number at least `4λ`
plus `K`. The four parts:

* the product: at most `2 / (log L)²`, at most `2 / a² = 512 λ² / ℓ²`;
* the truncation error: the total twin share is at most `2λ + 2B`, so the
  power bound gives at most `e` to the (`e (2λ + 2B) − (2m + 1)`), at most
  `e` to the `−2λ`, which is `1 / ℓ²`;
* the sieve's error term: at most `(3L)` to the `2m`, whose logarithm is about
  `8λ` times `ℓ / (16λ)`, so about `ℓ / 2`, below `ℓ − 2λ`;
* the small positions: `L` is about `e` to the `ℓ / (16 λ)`, below `N / ℓ²`.

Adding up gives at most `515 N λ² / ℓ²`.
-/

namespace RNS.BrunSharp

open RNS.BrunPureSieve RNS.BrunTwinCount RNS.BrunTruncation RNS.BrunTwinBound
open RNS.BrunAnalytic RNS.MertensSecond RNS.BrunSieveFacts

/-! ### The parts -/

/-- **Step (part 2).** The twin product over the wheels below `L` is at most `512 λ² / ℓ²` when
`log L ≥ a = ℓ / (16 λ)`. -/
private theorem sharp_product_le (hpb : twin_product_bound) {L : ℕ} (hL2n : 2 ≤ L)
    {a lam ell : ℝ} (ha0 : 0 < a) (hlogL1 : a ≤ Real.log L) (ha : a = ell / (16 * lam)) :
    ∏ p ∈ active_primes L, (1 - twin_g p) ≤ 512 * (lam ^ 2 / ell ^ 2) := by
  have hlogLpos : 0 < Real.log L := by linarith
  -- The product is at most 2 / (log L)², and 1 / log L ≤ 1 / a = 16 λ / ℓ.
  have h1 := hpb L hL2n
  have h2 : 1 / Real.log L ≤ 1 / a := one_div_le_one_div_of_le ha0 hlogL1
  have h3 : (1 / Real.log L) ^ 2 ≤ (1 / a) ^ 2 :=
    pow_le_pow_left₀ (div_pos one_pos hlogLpos).le h2 2
  have h4 : (1 / a) ^ 2 = 256 * (lam ^ 2 / ell ^ 2) := by
    rw [ha, one_div_div]; ring
  linarith

/-- **Step (part 3).** The twin roots over the sets of at most `2m` wheels below `L` are at most
`N / ℓ²`, when `log L ≤ a + 1`, `2m ≤ 8λ + 2K + 2`, `(8λ + 2K + 2)(a + 3) + 2λ ≤ ℓ`, `ℓ = e^λ` and
`N = e^ℓ`. -/
private theorem sharp_roots_le {L m K N : ℕ} {a lam ell : ℝ} (hL1' : (1 : ℝ) ≤ L)
    (hlogL2 : Real.log L ≤ a + 1) (htle : ((2 * m : ℕ) : ℝ) ≤ 8 * lam + (2 * K + 2))
    (hpoly : (8 * lam + (2 * K + 2)) * (a + 3) + 2 * lam ≤ ell)
    (hell : Real.exp lam = ell) (hN : Real.exp ell = N) :
    ∑ D ∈ (active_primes L).powerset.filter (fun D => D.card ≤ 2 * m),
      ((twin_rho D : ℕ) : ℝ) ≤ (N : ℝ) * (1 / ell ^ 2) := by
  have hell0 : 0 < ell := by rw [← hell]; exact Real.exp_pos _
  have hell2pos : (0 : ℝ) < ell ^ 2 := by positivity
  have hNpos : (0 : ℝ) < N := by rw [← hN]; exact Real.exp_pos _
  -- log ℓ² = 2λ and log N = ℓ, so the budget is the inequality `hpoly`.
  have hlogX : Real.log (ell ^ 2) = 2 * lam := by
    rw [Real.log_pow, ← hell, Real.log_exp]; norm_num
  have hlogN : Real.log N = ell := by rw [← hN, Real.log_exp]
  exact twin_rho_bounded_sets_le_div hL1' hlogL2 htle hell2pos hNpos
    (by rw [hlogX, hlogN]; exact hpoly)

/-- **Step (part 4).** The positions below `L` are at most `N / ℓ²`, when `L ≤ e^(a + 1)`,
`a + 1 + 2λ ≤ ℓ`, `ℓ = e^λ` and `N = e^ℓ`. -/
private theorem sharp_small_le {L N : ℕ} {a lam ell : ℝ} (hLexp : (L : ℝ) ≤ Real.exp (a + 1))
    (hsmall : a + 1 + 2 * lam ≤ ell) (hell : Real.exp lam = ell) (hN : Real.exp ell = N) :
    (L : ℝ) ≤ (N : ℝ) * (1 / ell ^ 2) := by
  have hell0 : 0 < ell := by rw [← hell]; exact Real.exp_pos _
  have hell2pos : (0 : ℝ) < ell ^ 2 := by positivity
  -- ℓ² = e^(2λ).
  have hell2 : ell ^ 2 = Real.exp (2 * lam) := by
    rw [← hell, ← Real.exp_nat_mul]; norm_num
  rw [mul_one_div, le_div_iff₀ hell2pos]
  calc (L : ℝ) * ell ^ 2 ≤ Real.exp (a + 1) * ell ^ 2 :=
        mul_le_mul_of_nonneg_right hLexp hell2pos.le
    _ = Real.exp (a + 1 + 2 * lam) := by rw [hell2, ← Real.exp_add]
    _ ≤ Real.exp ell := Real.exp_le_exp.mpr hsmall
    _ = N := hN

/-! ### The count -/

/-- **Key.** Given Mertens' bound on the prime reciprocals with constant `B ≥ 0`, Brun's sieve
inputs, `K ≥ 3B`, and `λ = log ℓ ≥ 22 + 2K` with `ℓ = log N`, the twin primes up to `N` number at
most `515 N λ² / ℓ²`. -/
theorem twin_prime_count_le_515_mul_sq_div_sq (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ x : ℝ, 2 ≤ x →
      (∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p) ≤ Real.log (Real.log x) + B)
    (hsb : twin_sifted_bound) (hcl : twin_count_le_sifted) (hes : esymm_power_bound)
    (hpb : twin_product_bound)
    (K : ℕ) (hK : 3 * B ≤ (K : ℝ))
    (lam ell : ℝ) (hlam : 22 + 2 * (K : ℝ) ≤ lam) (hell : Real.exp lam = ell)
    (N : ℕ) (hN : Real.exp ell = N) :
    (twin_prime_count N : ℝ) ≤ 515 * ((N : ℝ) * (lam ^ 2 / ell ^ 2)) := by
  -- Basic facts about λ and ℓ.
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hlam0 : 0 < lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  have hell0 : 0 < ell := by rw [← hell]; exact Real.exp_pos _
  -- λ³/3! ≤ e^λ (Mathlib's `Real.pow_div_factorial_le_exp`), and 3! = 6.
  have hcube : lam ^ 3 / 6 ≤ ell := by
    rw [← hell]
    have h := Real.pow_div_factorial_le_exp lam hlam0.le 3
    norm_num [Nat.factorial] at h
    exact h
  -- ℓ ≥ 80 λ (since λ² ≥ 484).
  have hl22 : 22 ≤ lam := by linarith
  have hlamsq : 484 ≤ lam ^ 2 := by nlinarith [hl22]
  have hell80 : 80 * lam ≤ ell := by
    have h1 : lam * 484 ≤ lam * lam ^ 2 := mul_le_mul_of_nonneg_left hlamsq hlam0.le
    have h2 : lam * lam ^ 2 = lam ^ 3 := by ring
    linarith
  have hNpos : (0 : ℝ) < N := by rw [← hN]; exact Real.exp_pos _
  have hell2pos : (0 : ℝ) < ell ^ 2 := by positivity
  -- a = ℓ / (16 λ), the logarithm of the largest wheel.
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ell / (16 * lam) := ⟨_, rfl⟩
  have h16 : 16 * lam * a = ell := by rw [ha]; field_simp
  have ha0 : 0 < a := by rw [ha]; positivity
  have hlama : lam * a = ell / 16 := by linarith
  have ha_le : a ≤ ell / 16 := by
    have : 1 * a ≤ lam * a := mul_le_mul_of_nonneg_right hlam1 ha0.le
    linarith
  have ha1 : 1 ≤ a := by
    by_contra hcon
    push Not at hcon
    have : lam * a < lam * 1 := mul_lt_mul_of_pos_left hcon hlam0
    linarith
  -- The largest wheel: L is the first whole number at least e^a.
  obtain ⟨L, hL2n, hlogL1, hLexp, hlogL2⟩ := exists_wheel_bound ha1
  have hL2' : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2n
  have hlogLpos : 0 < Real.log L := by linarith
  -- The total twin share is at most 2λ + 2B: log log L ≤ log ℓ = λ, since log L ≤ a + 1 ≤ ℓ.
  have hloglog : Real.log (Real.log L) ≤ lam := by
    have h1 : Real.log L ≤ ell := by linarith
    have h2 : Real.log (Real.log L) ≤ Real.log ell := Real.log_le_log hlogLpos h1
    rw [← hell, Real.log_exp] at h2
    exact h2
  have hSle := twin_g_sum_le_two_mul_prime_reciprocals L
  have hSB : ∑ p ∈ active_primes L, twin_g p ≤ 2 * lam + 2 * B := by
    have := hB (L : ℝ) hL2'
    linarith
  -- The stopping point: m is the first whole number at least 4λ, plus K.
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌈4 * lam⌉₊ + K := ⟨_, rfl⟩
  have hc1 : 4 * lam ≤ (⌈4 * lam⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈4 * lam⌉₊ : ℝ) < 4 * lam + 1 := Nat.ceil_lt_add_one (by linarith)
  have hmR : (m : ℝ) = (⌈4 * lam⌉₊ : ℝ) + K := by rw [hmdef]; push_cast; ring
  have htR : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have ht1R : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  -- Part 1: the truncation error is at most e^(−2λ) = 1/ℓ² (shared truncation step).
  have hE : ((active_primes L).val.map twin_g).esymm (2 * m + 1) ≤ 1 / ell ^ 2 := by
    have h5 := esymm_twin_le_exp_of_share_le hes L (2 * m + 1) (c := 2 * lam) (by linarith)
      hSB (by rw [ht1R, hmR]; linarith)
    have h6 : Real.exp (-(2 * lam)) = 1 / ell ^ 2 := by
      rw [Real.exp_neg, ← hell, ← Real.exp_nat_mul, one_div]; norm_num
    rwa [h6] at h5
  -- Part 2: the product is at most 512 λ² / ℓ².
  have hP := sharp_product_le hpb hL2n ha0 hlogL1 ha
  -- Part 3: the twin roots over the sets used are at most N / ℓ²
  -- (2m ≤ 8λ + 2K + 2 and (8λ + 2K + 2)(a + 3) + 2λ ≤ ℓ).
  have htle : ((2 * m : ℕ) : ℝ) ≤ 8 * lam + (2 * K + 2) := by
    rw [htR, hmR]; linarith
  have hKa : (2 * (K : ℝ) + 2) * a ≤ lam * a :=
    mul_le_mul_of_nonneg_right (by linarith) ha0.le
  have hpoly : (8 * lam + (2 * K + 2)) * (a + 3) + 2 * lam ≤ ell := by
    have e : (8 * lam + (2 * K + 2)) * (a + 3)
        = 8 * (lam * a) + (2 * (K : ℝ) + 2) * a + 3 * (8 * lam + (2 * K + 2)) := by ring
    rw [e]
    linarith
  have hR := sharp_roots_le (m := m) (by linarith) hlogL2 htle hpoly hell hN
  -- Part 4: the positions below L are at most N / ℓ².
  have hLN := sharp_small_le hLexp (by linarith) hell hN
  -- Adding up (shared `twin_prime_count_le_of_parts`), with 1/ℓ² ≤ λ²/ℓ² since λ ≥ 1.
  have hone : 1 / ell ^ 2 ≤ lam ^ 2 / ell ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith [hlamsq]) hell2pos.le
  have hPE : ∏ p ∈ active_primes L, (1 - twin_g p) +
      ((active_primes L).val.map twin_g).esymm (2 * m + 1) ≤ 513 * (lam ^ 2 / ell ^ 2) := by
    linarith
  have hsum := twin_prime_count_le_of_parts hsb hcl hPE hR hLN
  have hmul2 := mul_le_mul_of_nonneg_left hone hNpos.le
  have e3 : (N : ℝ) * (513 * (lam ^ 2 / ell ^ 2)) = 513 * ((N : ℝ) * (lam ^ 2 / ell ^ 2)) := by
    ring
  linarith

/-- The claim `twin_count_loglog`, from the sieve inequality, the link to sifted numbers, the power
bound, the twin product bound and Mertens' bound on prime reciprocals. -/
theorem twin_count_loglog_step (hsb : twin_sifted_bound) (hcl : twin_count_le_sifted)
    (hes : esymm_power_bound) (hpb : twin_product_bound) (hrec : prime_reciprocal_upper) :
    twin_count_loglog := by
  obtain ⟨B, hB0, hB⟩ := hrec
  obtain ⟨K, hKdef⟩ : ∃ K : ℕ, K = ⌈3 * B⌉₊ := ⟨_, rfl⟩
  have hK : 3 * B ≤ (K : ℝ) := by rw [hKdef]; exact Nat.le_ceil _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  -- Constant 515, starting point e^(e^(22 + 2K)).
  refine ⟨515, Real.exp (Real.exp (22 + 2 * (K : ℝ))), fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hN
  -- ℓ = log N ≥ e^(22 + 2K) > 0,
  have hell : Real.exp (22 + 2 * (K : ℝ)) ≤ Real.log N := by
    rw [← Real.log_exp (Real.exp (22 + 2 * (K : ℝ)))]
    exact Real.log_le_log (Real.exp_pos _) hN
  have hell0 : 0 < Real.log N := lt_of_lt_of_le (Real.exp_pos _) hell
  -- λ = log ℓ ≥ 22 + 2K.
  have hlam : 22 + 2 * (K : ℝ) ≤ Real.log (Real.log N) := by
    rw [← Real.log_exp (22 + 2 * (K : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) hell
  have h := twin_prime_count_le_515_mul_sq_div_sq B hB0 hB hsb hcl hes hpb K hK
    (Real.log (Real.log N)) (Real.log N) hlam
    (Real.exp_log hell0) N (Real.exp_log hNpos)
  calc (twin_prime_count N : ℝ)
      ≤ 515 * ((N : ℝ) * (Real.log (Real.log N) ^ 2 / Real.log N ^ 2)) := h
    _ = 515 * N * (Real.log (Real.log N) / Real.log N) ^ 2 := by rw [div_pow]; ring

end RNS.BrunSharp

#print axioms RNS.BrunSharp.twin_count_loglog_step
