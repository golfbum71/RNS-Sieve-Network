/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunTwinBound.Conclusions
import RNSNetwork.Nodes.BrunTwinCount.Conclusions
import RNSNetwork.Nodes.BrunAnalytic.Conclusions
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset -- `Finset.sum_powerset_insert`
import Mathlib.Algebra.BigOperators.Ring.Finset            -- `Finset.mul_sum`
import Mathlib.Algebra.Order.BigOperators.Ring.Finset      -- `Finset.prod_nonneg`
import Mathlib.Analysis.Complex.ExponentialBounds          -- `Real.pow_div_factorial_le_exp`
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Routine facts shared by Brun's sieve proofs

The small facts that both `BrunAnalytic` and `BrunSharp` use, kept once. This
file is not a node, holds no claims and draws no arrows.

* `twin_g_bounds`: each wheel's twin share lies between 0 and 2/p.
* `bounded_sets_sum_le_one_add_sum_pow`: the sum of products over the sets of
  at most `t` wheels is at most (1 + the sum of the weights)^t.
* `pow_div_factorial_le_exp_mul_sub`: S^n / n! ≤ e^(eS − n).
* `exists_wheel_bound`: the first whole number at least e^a, for a ≥ 1, lies
  between 2 and e^(a + 1), with a ≤ log L ≤ a + 1.
* `twin_g_sum_le_two_mul_prime_reciprocals`: the total twin share of the wheels
  below L is at most twice the prime reciprocals up to L.
* `twin_rho_bounded_sets_le`: the twin roots over the sets of at most t wheels
  below L come to at most (3L)^t; `twin_rho_bounded_sets_le_div` turns that into
  at most N/X against a budget on the logarithms.
* `esymm_twin_le_exp_neg`: the truncation error is at most e^(−c) when
  e × (total twin share) − n ≤ −c.
-/

namespace RNS.BrunSieveFacts

open RNS.BrunTwinBound RNS.BrunTwinCount

/-- **Routine.** Each twin share lies between 0 and 2/p. -/
theorem twin_g_bounds (p : ℕ) (hp : p.Prime) : 0 ≤ twin_g p ∧ twin_g p ≤ 2 * (1 / (p : ℝ)) := by
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  unfold twin_g
  constructor
  · split_ifs <;> positivity
  · split_ifs
    · linarith
    · exact le_of_eq (mul_one_div (2 : ℝ) (p : ℝ)).symm

/-- **Routine.** Each twin share of a prime wheel is at most 1: 1 ≤ 2 at p = 2, and 2 ≤ p
otherwise. -/
theorem twin_g_le_one (p : ℕ) (hp : p.Prime) : twin_g p ≤ 1 := by
  -- p is at least 2.
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  unfold twin_g
  rw [div_le_one (show (0 : ℝ) < (p : ℝ) by linarith)]
  split_ifs <;> linarith

/-- **Routine.** The twin roots of a set, as a real number: 1 at the wheel 2, 2 at every other
wheel. -/
theorem twin_rho_cast (D : Finset ℕ) :
    ((twin_rho D : ℕ) : ℝ) = ∏ p ∈ D, (if p = 2 then (1 : ℝ) else 2) := by
  unfold twin_rho
  rw [Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro p _
  split_ifs <;> simp

/-- **Routine.** For prime wheels the twin root count is the root count at shift 2: a prime
divides 2 exactly when it is 2. -/
theorem twin_rho_eq_shift_rho (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    twin_rho D = shift_rho 2 D :=
  Finset.prod_congr rfl fun p hp => by
    simp only [Nat.prime_dvd_prime_iff_eq (hD p hp) Nat.prime_two]

/-! ### Sums over the sets of at most `t` wheels -/

/-- **Routine.** A sum over the sets of size at most t, written with an if. -/
theorem bounded_sets_ite {ι : Type*} (W : Finset ι) (y : ι → ℝ) (t : ℕ) :
    ∑ D ∈ W.powerset.filter (fun D => D.card ≤ t), ∏ p ∈ D, y p
      = ∑ D ∈ W.powerset, if D.card ≤ t then ∏ p ∈ D, y p else 0 := by
  rw [Finset.sum_filter]

/-- **Routine.** Over sets of size 0 only the empty set counts, and its product is 1. -/
theorem bounded_sets_zero {ι : Type*} (W : Finset ι) (y : ι → ℝ) :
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
theorem bounded_sets_insert {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι) (ha : a ∉ s)
    (y : ι → ℝ) (t : ℕ) :
    ∑ D ∈ (insert a s).powerset.filter (fun D => D.card ≤ t + 1), ∏ p ∈ D, y p
      = ∑ D ∈ s.powerset.filter (fun D => D.card ≤ t + 1), ∏ p ∈ D, y p
        + y a * ∑ D ∈ s.powerset.filter (fun D => D.card ≤ t), ∏ p ∈ D, y p := by
  -- Split each set on whether it contains a.
  rw [bounded_sets_ite, bounded_sets_ite, bounded_sets_ite, Finset.sum_powerset_insert ha,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  -- For a set D without a,
  intro D hD
  have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
  -- inserting a adds one to the size and multiplies by y(a).
  rw [Finset.card_insert_of_notMem haD, Finset.prod_insert haD]
  by_cases h : D.card ≤ t
  · rw [if_pos (show D.card + 1 ≤ t + 1 by omega), if_pos h]
  · rw [if_neg (show ¬ (D.card + 1 ≤ t + 1) by omega), if_neg h]
    ring

/-- **Step.** The sum of products over sets of at most t wheels is at most (1 + the sum of the
weights)^t: each such product appears among the terms of that power. -/
theorem bounded_sets_sum_le_one_add_sum_pow (y : ℕ → ℝ) (W : Finset ℕ) :
    (∀ p ∈ W, 0 ≤ y p) → ∀ t : ℕ,
    ∑ D ∈ W.powerset.filter (fun D => D.card ≤ t), ∏ p ∈ D, y p ≤ (1 + ∑ p ∈ W, y p) ^ t := by
  -- Build up the wheels one at a time.
  induction W using Finset.induction_on with
  | empty =>
    intro _ t
    rw [Finset.sum_empty, add_zero, one_pow, Finset.powerset_empty]
    rw [Finset.sum_filter, Finset.sum_singleton]
    simp
  -- Adding a wheel a:
  | insert a s ha ih =>
    intro hy t
    have hys : ∀ p ∈ s, 0 ≤ y p := fun p hp => hy p (Finset.mem_insert_of_mem hp)
    have hya : 0 ≤ y a := hy a (Finset.mem_insert_self a s)
    have hY : 0 ≤ ∑ p ∈ s, y p := Finset.sum_nonneg hys
    -- t = 0 gives 1 on both sides.
    cases t with
    | zero =>
      rw [bounded_sets_zero, pow_zero]
    | succ t =>
      -- t + 1: use the insertion rule and the two cases of the induction,
      rw [bounded_sets_insert s a ha y t, Finset.sum_insert ha]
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
      -- then compare term by term.
      nlinarith [h1, h3, h4, h5]

/-! ### The truncation error as an exponential -/

/-- **Routine.** S^n / n! ≤ e^(eS − n), from the exponential series. -/
theorem pow_div_factorial_le_exp_mul_sub (S : ℝ) (hS : 0 ≤ S) (n : ℕ) :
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


/-! ### The wheels below `L` -/

/-- **Step.** For `a ≥ 1`, the first whole number `L` at least `e^a` is at least 2, has
`a ≤ log L ≤ a + 1`, and is at most `e^(a + 1)`. -/
theorem exists_wheel_bound {a : ℝ} (ha : 1 ≤ a) :
    ∃ L : ℕ, 2 ≤ L ∧ a ≤ Real.log L ∧ (L : ℝ) ≤ Real.exp (a + 1) ∧ Real.log L ≤ a + 1 := by
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = ⌈Real.exp a⌉₊ := ⟨_, rfl⟩
  have hL1 : Real.exp a ≤ (L : ℝ) := by rw [hLdef]; exact Nat.le_ceil _
  have hL2 : (L : ℝ) < Real.exp a + 1 := by
    rw [hLdef]; exact Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hea : 2 ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have hL2' : (2 : ℝ) ≤ (L : ℝ) := by linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  -- L ≤ e^a + 1 ≤ e · e^a = e^(a + 1).
  have hLexp : (L : ℝ) ≤ Real.exp (a + 1) := by
    rw [Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_left he2 (Real.exp_pos a).le
    linarith
  refine ⟨L, by exact_mod_cast hL2', ?_, hLexp, ?_⟩
  · rw [← Real.log_exp a]
    exact Real.log_le_log (Real.exp_pos _) hL1
  · calc Real.log L ≤ Real.log (Real.exp (a + 1)) := Real.log_le_log hLpos hLexp
      _ = a + 1 := Real.log_exp _

/-- **Routine.** The total twin share of the wheels below `L` is at most twice the sum of the
prime reciprocals up to `L`. -/
theorem twin_g_sum_le_two_mul_prime_reciprocals (L : ℕ) :
    ∑ p ∈ active_primes L, twin_g p
      ≤ 2 * ∑ p ∈ Finset.Ioc 0 ⌊(L : ℝ)⌋₊ with p.Prime, (1 : ℝ) / p := by
  have hWp : ∀ q ∈ active_primes L, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  rw [Nat.floor_natCast, Finset.mul_sum]
  calc ∑ p ∈ active_primes L, twin_g p ≤ ∑ p ∈ active_primes L, 2 * ((1 : ℝ) / p) :=
        Finset.sum_le_sum (fun p hp => (twin_g_bounds p (hWp p hp)).2)
    _ ≤ ∑ p ∈ Finset.Ioc 0 L with p.Prime, 2 * ((1 : ℝ) / p) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          unfold active_primes at hp
          rw [Finset.mem_filter, Finset.mem_range] at hp
          rw [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨hp.2.pos, hp.1.le⟩, hp.2⟩
        · intro p _ _
          positivity

/-- **Step.** The twin roots added over the sets of at most `t` wheels below `L` come to at most
`(3L)^t`: each wheel has one or two twin roots, so the sum is at most (1 + 2 × the number of
wheels)^t. -/
theorem twin_rho_bounded_sets_le (L t : ℕ) (hL1 : (1 : ℝ) ≤ L) :
    ∑ D ∈ (active_primes L).powerset.filter (fun D => D.card ≤ t), ((twin_rho D : ℕ) : ℝ)
      ≤ (3 * (L : ℝ)) ^ t := by
  -- There are at most L wheels.
  have hWcard : ((active_primes L).card : ℝ) ≤ (L : ℝ) := by
    have : (active_primes L).card ≤ L :=
      calc (active_primes L).card ≤ (Finset.range L).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = L := Finset.card_range L
    exact_mod_cast this
  -- The twin roots of a set: 1 at the wheel 2, 2 at every other wheel.
  simp only [twin_rho_cast]
  have hy : ∀ p ∈ active_primes L, (0 : ℝ) ≤ (if p = 2 then (1 : ℝ) else 2) := by
    intro p _
    split_ifs <;> norm_num
  -- The sum over sets of at most t wheels is at most (1 + the total)^t,
  have h1 := bounded_sets_sum_le_one_add_sum_pow (fun p => if p = 2 then (1 : ℝ) else 2)
    (active_primes L) hy t
  -- the total is at most 2 × the number of wheels,
  have h2 : ∑ p ∈ active_primes L, (if p = 2 then (1 : ℝ) else 2)
      ≤ ∑ p ∈ active_primes L, (2 : ℝ) :=
    Finset.sum_le_sum (fun p _ => by split_ifs <;> norm_num)
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  -- so 1 + total ≤ 3L.
  have h3 : 1 + ∑ p ∈ active_primes L, (if p = 2 then (1 : ℝ) else 2) ≤ 3 * (L : ℝ) := by
    linarith
  have h30 : 0 ≤ 1 + ∑ p ∈ active_primes L, (if p = 2 then (1 : ℝ) else 2) :=
    by linarith [Finset.sum_nonneg hy]
  have h4 : (1 + ∑ p ∈ active_primes L, (if p = 2 then (1 : ℝ) else 2)) ^ t
      ≤ (3 * (L : ℝ)) ^ t := pow_le_pow_left₀ h30 h3 _
  linarith

/-! ### The truncation error and the twin roots, against a budget -/

/-- **Step.** The truncation error of Brun's sieve: if `e × (total twin share) − n ≤ −c`, the
sum over the sets of `n` wheels of the products of their twin shares is at most `e^(−c)`. -/
theorem esymm_twin_le_exp_neg (hes : RNS.BrunTruncation.esymm_power_bound) {W : Finset ℕ}
    (hWp : ∀ p ∈ W, p.Prime) (n : ℕ) {c : ℝ}
    (h : Real.exp 1 * ∑ p ∈ W, twin_g p - (n : ℝ) ≤ -c) :
    (W.val.map twin_g).esymm n ≤ Real.exp (-c) := by
  have hS0 : 0 ≤ ∑ p ∈ W, twin_g p :=
    Finset.sum_nonneg (fun p hp => (twin_g_bounds p (hWp p hp)).1)
  -- The sets-of-size-n sum is at most S^n / n!, which is at most e^(eS − n) ≤ e^(−c).
  have h1 := hes W twin_g n (fun p hp => (twin_g_bounds p (hWp p hp)).1)
  have h2 := pow_div_factorial_le_exp_mul_sub (∑ p ∈ W, twin_g p) hS0 n
  have h3 := Real.exp_le_exp.mpr h
  linarith

/-- **Step.** The sieve's error term against a budget: the twin roots over the sets of at most
`t` wheels below `L` are at most `N / X`, when `log L ≤ a + 1`, `t ≤ T` and
`T (a + 3) + log X ≤ log N`. They are at most `(3L)^t`, and `t log(3L) ≤ T (a + 3)`. -/
theorem twin_rho_bounded_sets_le_div {L t N : ℕ} {a T X : ℝ} (hL1 : (1 : ℝ) ≤ L)
    (hlogL : Real.log L ≤ a + 1) (htle : (t : ℝ) ≤ T) (hX : 0 < X) (hN : (0 : ℝ) < N)
    (hbudget : T * (a + 3) + Real.log X ≤ Real.log N) :
    ∑ D ∈ (active_primes L).powerset.filter (fun D => D.card ≤ t), ((twin_rho D : ℕ) : ℝ)
      ≤ (N : ℝ) * (1 / X) := by
  have h4 := twin_rho_bounded_sets_le L t hL1
  have hLpos : (0 : ℝ) < L := by linarith
  have h3L : (0 : ℝ) < 3 * (L : ℝ) := by linarith
  -- log(3L) ≤ a + 3, since log 3 ≤ 2.
  have hlog3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have hlog3L : Real.log (3 * (L : ℝ)) ≤ a + 3 := by
    rw [Real.log_mul (by norm_num) hLpos.ne']
    linarith
  have hlog3L0 : 0 ≤ Real.log (3 * (L : ℝ)) := Real.log_nonneg (by linarith)
  have hT0 : 0 ≤ T := le_trans (Nat.cast_nonneg t) htle
  have hprod : (t : ℝ) * Real.log (3 * (L : ℝ)) ≤ T * (a + 3) :=
    mul_le_mul htle hlog3L hlog3L0 hT0
  -- So (3L)^t × X = e^(t log(3L) + log X) ≤ e^(log N) = N.
  have h5 : (3 * (L : ℝ)) ^ t * X ≤ (N : ℝ) := by
    have e1 : (3 * (L : ℝ)) ^ t = Real.exp ((t : ℝ) * Real.log (3 * (L : ℝ))) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos h3L _)]
    calc (3 * (L : ℝ)) ^ t * X
        = Real.exp ((t : ℝ) * Real.log (3 * (L : ℝ))) * Real.exp (Real.log X) := by
          rw [e1, Real.exp_log hX]
      _ = Real.exp ((t : ℝ) * Real.log (3 * (L : ℝ)) + Real.log X) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Real.log N) := Real.exp_le_exp.mpr (by linarith)
      _ = N := Real.exp_log hN
  have h6 : (3 * (L : ℝ)) ^ t ≤ (N : ℝ) * (1 / X) := by
    rw [mul_one_div, le_div_iff₀ hX]
    exact h5
  linarith

/-- **Step.** The truncation error from a bound on the total twin share: if the twin shares of the
wheels below `L` add up to at most `S ≥ 0`, and `11/4 · S − k ≤ −c`, then the sum over the sets of
`k` wheels of the products of their twin shares is at most `e^(−c)` (using `e ≤ 11/4`). -/
theorem esymm_twin_le_exp_of_share_le (hes : RNS.BrunTruncation.esymm_power_bound) (L k : ℕ)
    {S c : ℝ} (hS0 : 0 ≤ S) (hSB : ∑ p ∈ active_primes L, twin_g p ≤ S)
    (h : 11 / 4 * S - (k : ℝ) ≤ -c) :
    ((active_primes L).val.map twin_g).esymm k ≤ Real.exp (-c) := by
  have hWp : ∀ q ∈ active_primes L, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  -- With e ≤ 11/4, e × (total twin share) is at most 11/4 × S.
  have he : Real.exp 1 ≤ 11 / 4 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have h3 : Real.exp 1 * ∑ p ∈ active_primes L, twin_g p ≤ 11 / 4 * S :=
    calc Real.exp 1 * ∑ p ∈ active_primes L, twin_g p
        ≤ Real.exp 1 * S := mul_le_mul_of_nonneg_left hSB (Real.exp_pos 1).le
      _ ≤ 11 / 4 * S := mul_le_mul_of_nonneg_right he hS0
  exact esymm_twin_le_exp_neg hes hWp k (by linarith)

/-- **Step.** Adding up Brun's bound: with the wheels below `L` and an even stopping point `2m`, if
the product plus the truncation error is at most `α`, the twin roots over the sets used are at most
`N β`, and `L ≤ N γ`, then the twin primes up to `N` number at most `N α + N β + N γ`. -/
theorem twin_prime_count_le_of_parts (hsb : twin_sifted_bound) (hcl : twin_count_le_sifted)
    {L m N : ℕ} {α β γ : ℝ}
    (hPE : ∏ p ∈ active_primes L, (1 - twin_g p) +
      ((active_primes L).val.map twin_g).esymm (2 * m + 1) ≤ α)
    (hR : ∑ D ∈ (active_primes L).powerset.filter (fun D => D.card ≤ 2 * m),
      ((twin_rho D : ℕ) : ℝ) ≤ (N : ℝ) * β)
    (hLN : (L : ℝ) ≤ (N : ℝ) * γ) :
    (twin_prime_count N : ℝ) ≤ (N : ℝ) * α + (N : ℝ) * β + (N : ℝ) * γ := by
  have hWp : ∀ q ∈ active_primes L, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  -- The sieve inequality and the link from twin primes to sifted numbers (BrunTwinBound).
  have hmain := hsb (active_primes L) N (2 * m) hWp (even_two_mul m)
  have hlink : (twin_prime_count N : ℝ) ≤
      (L : ℝ) + ((RNS.BrunPureSieve.sifted (active_primes L) (fun n => n * (n + 2)) N).card : ℝ) := by
    exact_mod_cast hcl L N
  have hmul := mul_le_mul_of_nonneg_left hPE (Nat.cast_nonneg (α := ℝ) N)
  linarith

/-- **Step.** The twin product over the wheels below `L` is at most `2 (1/a)²` when
`0 < a ≤ log L` (from `BrunAnalytic.twin_product_bound`). -/
theorem twin_product_le_two_mul_inv_sq (hpb : RNS.BrunAnalytic.twin_product_bound) {L : ℕ}
    (hL2n : 2 ≤ L) {a : ℝ} (ha0 : 0 < a) (h : a ≤ Real.log L) :
    ∏ p ∈ active_primes L, (1 - twin_g p) ≤ 2 * (1 / a) ^ 2 := by
  have hlogLpos : 0 < Real.log L := by linarith
  -- The product is at most 2 / (log L)², and 1 / log L ≤ 1 / a.
  have h1 := hpb L hL2n
  have h2 : 1 / Real.log L ≤ 1 / a := one_div_le_one_div_of_le ha0 h
  have h3 : (1 / Real.log L) ^ 2 ≤ (1 / a) ^ 2 :=
    pow_le_pow_left₀ (div_pos one_pos hlogLpos).le h2 2
  linarith

/-- **Step.** The positions below the largest wheel `L` are at most `N / X` when `L ≤ e^A`,
`X = e^c`, `A + c ≤ ℓ` and `N = e^ℓ`. -/
theorem wheel_le_mul_one_div {L N : ℕ} {A c ell X : ℝ} (hLexp : (L : ℝ) ≤ Real.exp A)
    (hX : X = Real.exp c) (h : A + c ≤ ell) (hN : Real.exp ell = N) :
    (L : ℝ) ≤ (N : ℝ) * (1 / X) := by
  have hXpos : 0 < X := by rw [hX]; exact Real.exp_pos c
  rw [mul_one_div, le_div_iff₀ hXpos]
  calc (L : ℝ) * X ≤ Real.exp A * X := mul_le_mul_of_nonneg_right hLexp hXpos.le
    _ = Real.exp (A + c) := by rw [hX, ← Real.exp_add]
    _ ≤ Real.exp ell := Real.exp_le_exp.mpr h
    _ = N := hN

end RNS.BrunSieveFacts
