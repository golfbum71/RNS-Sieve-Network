/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunSharp.Conclusions
import RNSNetwork.Nodes.BrunAnalytic.Conclusions
import RNSNetwork.Nodes.BrunTruncation.Conclusions
import RNSNetwork.Nodes.MertensSecond.Conclusions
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

Built clean by `lake build RNSSolutions` on 2026-12-26; `#print axioms` shows only
the standard three.

Imports claims only, never other nodes' proofs. The small facts about twin
shares, the sum over the sets of at most `t` wheels, and the exponential form
of the power bound are the same as in `RNSSolutions/BrunAnalytic.lean`,
repeated here because a proof file may not import another node's proofs.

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
open RNS.BrunAnalytic RNS.MertensSecond

/-! ### Small facts (as in BrunAnalytic) -/

/-- **Routine.** Each twin share lies between 0 and 2/p. -/
theorem twin_g_bounds' (p : ℕ) (hp : p.Prime) :
    0 ≤ twin_g p ∧ twin_g p ≤ 2 * (1 / (p : ℝ)) := by
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  unfold twin_g
  constructor
  · split_ifs <;> positivity
  · split_ifs
    · linarith
    · exact le_of_eq (mul_one_div (2 : ℝ) (p : ℝ)).symm

/-- **Routine.** A sum over the sets of size at most t, written with an if. -/
theorem bounded_sets_ite' (W : Finset ℕ) (y : ℕ → ℝ) (t : ℕ) :
    ∑ D ∈ W.powerset.filter (fun D => D.card ≤ t), ∏ p ∈ D, y p
      = ∑ D ∈ W.powerset, if D.card ≤ t then ∏ p ∈ D, y p else 0 := by
  rw [Finset.sum_filter]

/-- **Routine.** Over sets of size 0 only the empty set counts, and its product is 1. -/
theorem bounded_sets_zero' (W : Finset ℕ) (y : ℕ → ℝ) :
    ∑ D ∈ W.powerset.filter (fun D => D.card ≤ 0), ∏ p ∈ D, y p = 1 := by
  have h : W.powerset.filter (fun D => D.card ≤ 0) = {∅} := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Nat.le_zero,
      Finset.card_eq_zero]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨Finset.empty_subset _, rfl⟩
  rw [h, Finset.sum_singleton, Finset.prod_empty]

/-- **Routine.** Adding one wheel a: sets of size at most t + 1 either avoid a, or contain a
together with a set of size at most t. -/
theorem bounded_sets_insert' (s : Finset ℕ) (a : ℕ) (ha : a ∉ s) (y : ℕ → ℝ) (t : ℕ) :
    ∑ D ∈ (insert a s).powerset.filter (fun D => D.card ≤ t + 1), ∏ p ∈ D, y p
      = ∑ D ∈ s.powerset.filter (fun D => D.card ≤ t + 1), ∏ p ∈ D, y p
        + y a * ∑ D ∈ s.powerset.filter (fun D => D.card ≤ t), ∏ p ∈ D, y p := by
  rw [bounded_sets_ite', bounded_sets_ite', bounded_sets_ite', Finset.sum_powerset_insert ha,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro D hD
  have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
  rw [Finset.card_insert_of_notMem haD, Finset.prod_insert haD]
  by_cases h : D.card ≤ t
  · rw [if_pos (show D.card + 1 ≤ t + 1 by omega), if_pos h]
  · rw [if_neg (show ¬ (D.card + 1 ≤ t + 1) by omega), if_neg h]
    ring

/-- **Step.** The sum of products over sets of at most t wheels is at most (1 + the sum of the
weights)^t. -/
theorem bounded_sets_sum' (y : ℕ → ℝ) (W : Finset ℕ) : (∀ p ∈ W, 0 ≤ y p) → ∀ t : ℕ,
    ∑ D ∈ W.powerset.filter (fun D => D.card ≤ t), ∏ p ∈ D, y p ≤ (1 + ∑ p ∈ W, y p) ^ t := by
  induction W using Finset.induction_on with
  | empty =>
    intro _ t
    rw [Finset.sum_empty, add_zero, one_pow, Finset.powerset_empty]
    rw [Finset.sum_filter, Finset.sum_singleton]
    simp
  | insert a s ha ih =>
    intro hy t
    have hys : ∀ p ∈ s, 0 ≤ y p := fun p hp => hy p (Finset.mem_insert_of_mem hp)
    have hya : 0 ≤ y a := hy a (Finset.mem_insert_self a s)
    have hY : 0 ≤ ∑ p ∈ s, y p := Finset.sum_nonneg hys
    cases t with
    | zero =>
      rw [bounded_sets_zero', pow_zero]
    | succ t =>
      rw [bounded_sets_insert' s a ha y t, Finset.sum_insert ha]
      have h1 := ih hys (t + 1)
      have h2 := ih hys t
      have hb : 0 ≤ 1 + ∑ p ∈ s, y p := by linarith
      have hpow : (1 + ∑ p ∈ s, y p) ^ t ≤ (1 + (y a + ∑ p ∈ s, y p)) ^ t :=
        pow_le_pow_left₀ hb (by linarith) t
      have h3 := mul_le_mul_of_nonneg_left h2 hya
      have e1 : (1 + (y a + ∑ p ∈ s, y p)) ^ (t + 1)
          = (1 + (y a + ∑ p ∈ s, y p)) ^ t * (1 + (y a + ∑ p ∈ s, y p)) := pow_succ _ _
      have e2 : (1 + ∑ p ∈ s, y p) ^ (t + 1) = (1 + ∑ p ∈ s, y p) ^ t * (1 + ∑ p ∈ s, y p) :=
        pow_succ _ _
      rw [e2] at h1
      rw [e1]
      have h4 := mul_le_mul_of_nonneg_right hpow hb
      have h5 := mul_le_mul_of_nonneg_left hpow hya
      nlinarith [h1, h3, h4, h5]

/-- **Routine.** S^n / n! ≤ e^(eS − n), from the exponential series. -/
theorem pow_div_fact_le' (S : ℝ) (hS : 0 ≤ S) (n : ℕ) :
    S ^ n / (n.factorial : ℝ) ≤ Real.exp (Real.exp 1 * S - n) := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg (Real.exp_pos 1).le hS) n
  rw [mul_pow] at h
  have he : (0 : ℝ) < Real.exp 1 ^ n := pow_pos (Real.exp_pos 1) n
  have hn : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [Real.exp_sub, hn, le_div_iff₀ he]
  calc S ^ n / (n.factorial : ℝ) * Real.exp 1 ^ n
      = Real.exp 1 ^ n * S ^ n / (n.factorial : ℝ) := by ring
    _ ≤ Real.exp (Real.exp 1 * S) := h

/-- **Routine.** λ³/6 ≤ e^λ for λ ≥ 0. -/
theorem cube_div_six_le_exp (x : ℝ) (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  exact h

/-! ### The count -/

-- Long proof with logarithms and exponentials; the default heartbeat limit runs out.
set_option maxHeartbeats 1000000 in
/-- **Key.** With ℓ = log N and λ = log ℓ, once λ ≥ 22 + 2K, the twin count up to N is at most
515 N λ² / ℓ². Roadmap: wheels below L ≈ e^(ℓ/(16λ)), stopping point 2m with m ≈ 4λ + K. Part 1:
the truncation error is at most 1/ℓ². Part 2: the product is at most 512 λ²/ℓ². Part 3: the
sieve's error term is at most N/ℓ². Part 4: the positions below L are at most N/ℓ². -/
theorem sharp_core (B : ℝ) (hB0 : 0 ≤ B)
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
  have hlamne : lam ≠ 0 := hlam0.ne'
  have hellne : ell ≠ 0 := hell0.ne'
  have hcube : lam ^ 3 / 6 ≤ ell := by rw [← hell]; exact cube_div_six_le_exp lam hlam0.le
  -- ℓ ≥ 80 λ (since λ² ≥ 484).
  have hl22 : 22 ≤ lam := by linarith
  have hlamsq : 484 ≤ lam ^ 2 := by nlinarith [hl22]
  have hell80 : 80 * lam ≤ ell := by
    have h1 : lam * 484 ≤ lam * lam ^ 2 := mul_le_mul_of_nonneg_left hlamsq hlam0.le
    have h2 : lam * lam ^ 2 = lam ^ 3 := by ring
    linarith
  have hNpos : (0 : ℝ) < N := by rw [← hN]; exact Real.exp_pos _
  have hell2pos : (0 : ℝ) < ell ^ 2 := by positivity
  -- ℓ² = e^(2λ).
  have hell2 : ell ^ 2 = Real.exp (2 * lam) := by
    rw [← hell, ← Real.exp_nat_mul]; norm_num
  -- a = ℓ / (16 λ).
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
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = ⌈Real.exp a⌉₊ := ⟨_, rfl⟩
  have hL1 : Real.exp a ≤ (L : ℝ) := by rw [hLdef]; exact Nat.le_ceil _
  have hL2 : (L : ℝ) < Real.exp a + 1 := by
    rw [hLdef]; exact Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hea : 2 ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have hL2' : (2 : ℝ) ≤ (L : ℝ) := by linarith
  have hL2n : 2 ≤ L := by exact_mod_cast hL2'
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlogL1 : a ≤ Real.log L := by
    rw [← Real.log_exp a]; exact Real.log_le_log (Real.exp_pos _) hL1
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hLexp : (L : ℝ) ≤ Real.exp (a + 1) := by
    rw [Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_left he2 (Real.exp_pos a).le
    linarith
  have hlogL2 : Real.log L ≤ a + 1 := by
    calc Real.log L ≤ Real.log (Real.exp (a + 1)) := Real.log_le_log hLpos hLexp
      _ = a + 1 := Real.log_exp _
  have hlogLpos : 0 < Real.log L := by linarith
  have hWp : ∀ q ∈ active_primes L, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  -- The total twin share is at most 2λ + 2B.
  have hS0 : 0 ≤ ∑ p ∈ active_primes L, twin_g p :=
    Finset.sum_nonneg (fun p hp => (twin_g_bounds' p (hWp p hp)).1)
  have hSle : ∑ p ∈ active_primes L, twin_g p
      ≤ 2 * ∑ p ∈ Finset.Ioc 0 ⌊(L : ℝ)⌋₊ with p.Prime, (1 : ℝ) / p := by
    rw [Nat.floor_natCast, Finset.mul_sum]
    calc ∑ p ∈ active_primes L, twin_g p ≤ ∑ p ∈ active_primes L, 2 * ((1 : ℝ) / p) :=
          Finset.sum_le_sum (fun p hp => (twin_g_bounds' p (hWp p hp)).2)
      _ ≤ ∑ p ∈ Finset.Ioc 0 L with p.Prime, 2 * ((1 : ℝ) / p) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            unfold active_primes at hp
            rw [Finset.mem_filter, Finset.mem_range] at hp
            rw [Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨⟨hp.2.pos, hp.1.le⟩, hp.2⟩
          · intro p _ _
            positivity
  -- log log L ≤ log ℓ = λ, since log L ≤ a + 1 ≤ ℓ.
  have hloglog : Real.log (Real.log L) ≤ lam := by
    have h1 : Real.log L ≤ ell := by linarith
    have h2 : Real.log (Real.log L) ≤ Real.log ell := Real.log_le_log hlogLpos h1
    rw [← hell, Real.log_exp] at h2
    exact h2
  have hSB : ∑ p ∈ active_primes L, twin_g p ≤ 2 * lam + 2 * B := by
    have := hB (L : ℝ) hL2'
    linarith
  -- The stopping point: m is the first whole number at least 4λ, plus K.
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = ⌈4 * lam⌉₊ + K := ⟨_, rfl⟩
  have hc1 : 4 * lam ≤ (⌈4 * lam⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈4 * lam⌉₊ : ℝ) < 4 * lam + 1 := Nat.ceil_lt_add_one (by linarith)
  have hmR : (m : ℝ) = (⌈4 * lam⌉₊ : ℝ) + K := by rw [hmdef]; push_cast; ring
  have ht : Even (2 * m) := even_two_mul m
  have htR : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have ht1R : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  -- Part 1: the truncation error is at most 1/ℓ².
  have hE : esymm_k (active_primes L) twin_g (2 * m + 1) ≤ 1 / ell ^ 2 := by
    have h1 := hes (active_primes L) twin_g (2 * m + 1)
      (fun p hp => (twin_g_bounds' p (hWp p hp)).1)
    have h2 := pow_div_fact_le' (∑ p ∈ active_primes L, twin_g p) hS0 (2 * m + 1)
    have he : Real.exp 1 ≤ 11 / 4 := (Real.exp_one_lt_d9.trans (by norm_num)).le
    have h3 : Real.exp 1 * ∑ p ∈ active_primes L, twin_g p ≤ 11 / 4 * (2 * lam + 2 * B) := by
      calc Real.exp 1 * ∑ p ∈ active_primes L, twin_g p
          ≤ Real.exp 1 * (2 * lam + 2 * B) :=
            mul_le_mul_of_nonneg_left hSB (Real.exp_pos 1).le
        _ ≤ 11 / 4 * (2 * lam + 2 * B) := mul_le_mul_of_nonneg_right he (by linarith)
    have h4 : Real.exp 1 * ∑ p ∈ active_primes L, twin_g p - ((2 * m + 1 : ℕ) : ℝ)
        ≤ -(2 * lam) := by
      rw [ht1R, hmR]; linarith
    have h5 := Real.exp_le_exp.mpr h4
    have h6 : Real.exp (-(2 * lam)) = 1 / ell ^ 2 := by
      rw [Real.exp_neg, hell2, one_div]
    rw [h6] at h5
    linarith
  -- Part 2: the product is at most 512 λ² / ℓ².
  have hP : ∏ p ∈ active_primes L, (1 - twin_g p) ≤ 512 * (lam ^ 2 / ell ^ 2) := by
    have h1 := hpb L hL2n
    have h2 : 1 / Real.log L ≤ 1 / a := one_div_le_one_div_of_le ha0 hlogL1
    have h3 : (1 / Real.log L) ^ 2 ≤ (1 / a) ^ 2 :=
      pow_le_pow_left₀ (div_pos one_pos hlogLpos).le h2 2
    have h4 : (1 / a) ^ 2 = 256 * (lam ^ 2 / ell ^ 2) := by
      rw [ha, one_div_div]; ring
    linarith
  -- Part 3: the twin roots over the sets used are at most N / ℓ².
  have hR : ∑ D ∈ (active_primes L).powerset.filter (fun D => D.card ≤ 2 * m),
      ((twin_rho D : ℕ) : ℝ) ≤ (N : ℝ) * (1 / ell ^ 2) := by
    have hL1' : (1 : ℝ) ≤ L := by linarith
    have hWcard : ((active_primes L).card : ℝ) ≤ (L : ℝ) := by
      have : (active_primes L).card ≤ L :=
        calc (active_primes L).card ≤ (Finset.range L).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = L := Finset.card_range L
      exact_mod_cast this
    have hrho : ∀ D : Finset ℕ,
        ((twin_rho D : ℕ) : ℝ) = ∏ p ∈ D, (if p = 2 then (1 : ℝ) else 2) := by
      intro D
      unfold twin_rho
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p _
      split_ifs <;> simp
    simp only [hrho]
    have hy : ∀ p ∈ active_primes L, (0 : ℝ) ≤ (if p = 2 then (1 : ℝ) else 2) := by
      intro p _
      split_ifs <;> norm_num
    have h1 := bounded_sets_sum' (fun p => if p = 2 then (1 : ℝ) else 2) (active_primes L) hy
      (2 * m)
    have h2 : ∑ p ∈ active_primes L, (if p = 2 then (1 : ℝ) else 2)
        ≤ ∑ p ∈ active_primes L, (2 : ℝ) :=
      Finset.sum_le_sum (fun p _ => by split_ifs <;> norm_num)
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : 1 + ∑ p ∈ active_primes L, (if p = 2 then (1 : ℝ) else 2) ≤ 3 * (L : ℝ) := by
      linarith
    have h30 : 0 ≤ 1 + ∑ p ∈ active_primes L, (if p = 2 then (1 : ℝ) else 2) :=
      by linarith [Finset.sum_nonneg hy]
    have h4 : (1 + ∑ p ∈ active_primes L, (if p = 2 then (1 : ℝ) else 2)) ^ (2 * m)
        ≤ (3 * (L : ℝ)) ^ (2 * m) := pow_le_pow_left₀ h30 h3 _
    have h3L : (0 : ℝ) < 3 * (L : ℝ) := by linarith
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have hlog3L : Real.log (3 * (L : ℝ)) ≤ a + 3 := by
      rw [Real.log_mul (by norm_num) hLpos.ne']
      linarith
    have hlog3L0 : 0 ≤ Real.log (3 * (L : ℝ)) := Real.log_nonneg (by linarith)
    -- 2m ≤ 8λ + 2K + 2,
    have htle : ((2 * m : ℕ) : ℝ) ≤ 8 * lam + (2 * K + 2) := by
      rw [htR, hmR]; linarith
    -- (8λ + 2K + 2)(a + 3) + 2λ ≤ ℓ:
    have hKa : (2 * (K : ℝ) + 2) * a ≤ lam * a :=
      mul_le_mul_of_nonneg_right (by linarith) ha0.le
    have hpoly : (8 * lam + (2 * K + 2)) * (a + 3) + 2 * lam ≤ ell := by
      have e : (8 * lam + (2 * K + 2)) * (a + 3)
          = 8 * (lam * a) + (2 * (K : ℝ) + 2) * a + 3 * (8 * lam + (2 * K + 2)) := by ring
      rw [e]
      linarith
    have hprod : ((2 * m : ℕ) : ℝ) * Real.log (3 * (L : ℝ))
        ≤ (8 * lam + (2 * K + 2)) * (a + 3) :=
      mul_le_mul htle hlog3L hlog3L0 (by linarith)
    have h5 : (3 * (L : ℝ)) ^ (2 * m) * ell ^ 2 ≤ (N : ℝ) := by
      have e1 : (3 * (L : ℝ)) ^ (2 * m)
          = Real.exp (((2 * m : ℕ) : ℝ) * Real.log (3 * (L : ℝ))) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos h3L _)]
      rw [e1, hell2, ← Real.exp_add, ← hN]
      apply Real.exp_le_exp.mpr
      linarith
    have h6 : (3 * (L : ℝ)) ^ (2 * m) ≤ (N : ℝ) * (1 / ell ^ 2) := by
      rw [mul_one_div, le_div_iff₀ hell2pos]
      exact h5
    linarith
  -- Part 4: the positions below L are at most N / ℓ².
  have hLN : (L : ℝ) ≤ (N : ℝ) * (1 / ell ^ 2) := by
    rw [mul_one_div, le_div_iff₀ hell2pos]
    have hsmall : a + 1 + 2 * lam ≤ ell := by linarith
    calc (L : ℝ) * ell ^ 2 ≤ Real.exp (a + 1) * ell ^ 2 :=
          mul_le_mul_of_nonneg_right hLexp hell2pos.le
      _ = Real.exp (a + 1 + 2 * lam) := by rw [hell2, ← Real.exp_add]
      _ ≤ Real.exp ell := Real.exp_le_exp.mpr hsmall
      _ = N := hN
  -- Adding up.
  have hmain := hsb (active_primes L) N (2 * m) hWp ht
  have hlink := hcl L N
  have hlink' : (twin_prime_count N : ℝ)
      ≤ (L : ℝ) + ((sifted (active_primes L) (fun n => n * (n + 2)) N).card : ℝ) := by
    exact_mod_cast hlink
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := hNpos.le
  -- 1/ℓ² ≤ λ²/ℓ², since λ ≥ 1.
  have hone : 1 / ell ^ 2 ≤ lam ^ 2 / ell ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith [hlamsq]) hell2pos.le
  have hPE : ∏ p ∈ active_primes L, (1 - twin_g p) + esymm_k (active_primes L) twin_g (2 * m + 1)
      ≤ 513 * (lam ^ 2 / ell ^ 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hPE hN0
  have hmul2 := mul_le_mul_of_nonneg_left hone hN0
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
  have h := sharp_core B hB0 hB hsb hcl hes hpb K hK (Real.log (Real.log N)) (Real.log N) hlam
    (Real.exp_log hell0) N (Real.exp_log hNpos)
  calc (twin_prime_count N : ℝ)
      ≤ 515 * ((N : ℝ) * (Real.log (Real.log N) ^ 2 / Real.log N ^ 2)) := h
    _ = 515 * N * (Real.log (Real.log N) / Real.log N) ^ 2 := by rw [div_pow]; ring

end RNS.BrunSharp

#print axioms RNS.BrunSharp.twin_count_loglog_step
