/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunTwinBound.Conclusions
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
-/

namespace RNS.BrunSieveFacts

open RNS.BrunTwinBound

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

/-! ### Sums over the sets of at most `t` wheels -/

/-- **Routine.** A sum over the sets of size at most t, written with an if. -/
theorem bounded_sets_ite (W : Finset ℕ) (y : ℕ → ℝ) (t : ℕ) :
    ∑ D ∈ W.powerset.filter (fun D => D.card ≤ t), ∏ p ∈ D, y p
      = ∑ D ∈ W.powerset, if D.card ≤ t then ∏ p ∈ D, y p else 0 := by
  rw [Finset.sum_filter]

/-- **Routine.** Over sets of size 0 only the empty set counts, and its product is 1. -/
theorem bounded_sets_zero (W : Finset ℕ) (y : ℕ → ℝ) :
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
theorem bounded_sets_insert (s : Finset ℕ) (a : ℕ) (ha : a ∉ s) (y : ℕ → ℝ) (t : ℕ) :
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


end RNS.BrunSieveFacts
