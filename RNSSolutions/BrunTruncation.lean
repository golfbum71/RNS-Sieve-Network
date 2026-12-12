/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunTruncation.Conclusions
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset -- `Finset.sum_powerset_insert`
import Mathlib.Algebra.BigOperators.Ring.Finset            -- `Finset.mul_sum`
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset -- `Finset.prod_le_one₀`
import Mathlib.Algebra.Order.BigOperators.Ring.Finset      -- `Finset.prod_nonneg`
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Proofs for BrunTruncation

Imports claims only, never other nodes' proofs. Rests on no other node.

Built clean by `lake build RNSSolutions` on 2026-11-06; `#print axioms` shows only
the standard three.

Idea. Add one wheel at a time. Adding a wheel with share `a` multiplies the
product by one minus `a`. In the stopped sum, the sets that leave the new
wheel out give the old stopped sum, and the sets that use it give minus `a`
times the old sum stopped one step earlier. So the signed error for the
bigger set of wheels is the old signed error plus `a` times the old signed
error one step earlier. Both are at least zero, which gives the lower bound;
each is at most its sum over sets of one more wheel, and those two sums add
up to the new one, which gives the upper bound.

For the power bound: adding a wheel with share `a` to wheels with total `S`,
the sets of `k + 1` wheels give the old ones plus `a` times the old sets of
`k` wheels. The binomial expansion of the new total to the power `k + 1`
starts with `S` to that power plus `k + 1` times `a` times `S` to the `k`,
which covers both.
-/

namespace RNS.BrunTruncation

open Finset

/-! ### Adding one wheel -/

/-- **Routine.** The truncated sum written over all sets, with the long ones counted as 0. -/
theorem trunc_prod_ite (W : Finset ℕ) (x : ℕ → ℝ) (t : ℕ) :
    trunc_prod W x t =
      ∑ D ∈ W.powerset, if D.card ≤ t then (-1 : ℝ) ^ D.card * ∏ p ∈ D, x p else 0 := by
  unfold trunc_prod
  rw [Finset.sum_filter]

/-- **Routine.** The k-th elementary symmetric sum written over all sets, with the wrong-sized ones
counted as 0. -/
theorem esymm_ite (W : Finset ℕ) (x : ℕ → ℝ) (k : ℕ) :
    esymm_k W x k = ∑ D ∈ W.powerset, if D.card = k then ∏ p ∈ D, x p else 0 := by
  unfold esymm_k
  rw [Finset.sum_filter]

/-- **Routine.** The only set with no members is the empty set. -/
theorem filter_card_zero (W : Finset ℕ) :
    W.powerset.filter (fun D => D.card = 0) = {∅} := by
  ext D
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.card_eq_zero]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨Finset.empty_subset _, rfl⟩

/-- **Routine.** Truncating at 0 wheels leaves just the empty set's term, 1. -/
theorem trunc_prod_zero (W : Finset ℕ) (x : ℕ → ℝ) : trunc_prod W x 0 = 1 := by
  unfold trunc_prod
  have h : W.powerset.filter (fun D => D.card ≤ 0) = W.powerset.filter (fun D => D.card = 0) :=
    Finset.filter_congr (fun D _ => Nat.le_zero)
  rw [h, filter_card_zero, Finset.sum_singleton]
  simp

/-- **Routine.** The 0-th elementary symmetric sum is 1. -/
theorem esymm_zero (W : Finset ℕ) (x : ℕ → ℝ) : esymm_k W x 0 = 1 := by
  unfold esymm_k
  rw [filter_card_zero, Finset.sum_singleton]
  simp

/-- **Key.** Adding one wheel a: the new truncated sum at t + 1 is the old one at t + 1 minus (share
of a) × the old one at t. -/
theorem trunc_prod_insert (s : Finset ℕ) (a : ℕ) (ha : a ∉ s) (x : ℕ → ℝ) (t : ℕ) :
    trunc_prod (insert a s) x (t + 1) = trunc_prod s x (t + 1) - x a * trunc_prod s x t := by
  -- Split the sets into those without a and those with a.
  rw [trunc_prod_ite, trunc_prod_ite, trunc_prod_ite, Finset.sum_powerset_insert ha,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  -- For a set D without a, compare D ∪ {a}:
  intro D hD
  have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
  -- it has one more member, and its product has one more factor (share of a).
  rw [Finset.card_insert_of_notMem haD, Finset.prod_insert haD]
  -- It is counted at t + 1 exactly when D is counted at t.
  by_cases h : D.card ≤ t
  · rw [if_pos (show D.card + 1 ≤ t + 1 by omega), if_pos h]
    ring
  · rw [if_neg (show ¬ (D.card + 1 ≤ t + 1) by omega), if_neg h]
    ring

/-- **Key.** Adding one wheel a: the (k + 1)-th symmetric sum gains (share of a) × the k-th. -/
theorem esymm_insert (s : Finset ℕ) (a : ℕ) (ha : a ∉ s) (x : ℕ → ℝ) (k : ℕ) :
    esymm_k (insert a s) x (k + 1) = esymm_k s x (k + 1) + x a * esymm_k s x k := by
  -- Split the sets into those without a and those with a.
  rw [esymm_ite, esymm_ite, esymm_ite, Finset.sum_powerset_insert ha, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  -- For a set D without a, D ∪ {a} has one more member and one more factor.
  intro D hD
  have haD : a ∉ D := fun h => ha (Finset.mem_powerset.mp hD h)
  rw [Finset.card_insert_of_notMem haD, Finset.prod_insert haD]
  by_cases h : D.card = k
  · rw [if_pos (show D.card + 1 = k + 1 by omega), if_pos h]
  · rw [if_neg (show ¬ (D.card + 1 = k + 1) by omega), if_neg h]
    ring

/-- **Routine.** With no wheels, the truncated sum is 1. -/
theorem trunc_prod_empty (x : ℕ → ℝ) (t : ℕ) : trunc_prod ∅ x t = 1 := by
  rw [trunc_prod_ite, Finset.powerset_empty, Finset.sum_singleton]
  simp

/-- **Routine.** With no wheels, the symmetric sums past 0 are 0. -/
theorem esymm_empty_succ (x : ℕ → ℝ) (k : ℕ) : esymm_k ∅ x (k + 1) = 0 := by
  rw [esymm_ite, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    if_neg (show ¬ (0 = k + 1) by omega)]

/-! ### Stopping early -/

/-- The claim `truncation_error`. -/
theorem truncation_error_holds : truncation_error := by
  intro W x
  -- Add the wheels one at a time.
  induction W using Finset.induction_on with
  -- No wheels: the error is 0, and so is the next term.
  | empty =>
    intro t _
    rw [trunc_prod_empty, Finset.prod_empty, sub_self, mul_zero, esymm_empty_succ]
    exact ⟨le_refl 0, le_refl 0⟩
  -- Adding a wheel a with share between 0 and 1.
  | insert a s ha ih =>
    intro t hx
    -- The other shares are between 0 and 1,
    have hxs : ∀ p ∈ s, 0 ≤ x p ∧ x p ≤ 1 := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    -- and so is the share of a.
    have hxa0 : 0 ≤ x a := (hx a (Finset.mem_insert_self a s)).1
    have hxa1 : x a ≤ 1 := (hx a (Finset.mem_insert_self a s)).2
    -- The product over the old wheels is between 0 and 1.
    have hP0 : 0 ≤ ∏ p ∈ s, (1 - x p) :=
      Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hxs p hp).2)
    have hP1 : ∏ p ∈ s, (1 - x p) ≤ 1 :=
      Finset.prod_le_one₀ (fun p hp => sub_nonneg.mpr (hxs p hp).2)
        (fun p hp => by linarith [(hxs p hp).1])
    -- Split off a's factor (1 − share of a).
    rw [Finset.prod_insert ha]
    -- Two cases on t.
    cases t with
    -- t = 0: the truncated sum is 1, and the next term is (old sum of shares) + share of a.
    | zero =>
      rw [trunc_prod_zero, pow_zero, one_mul, esymm_insert s a ha x 0, esymm_zero]
      obtain ⟨h1, h2⟩ := ih 0 hxs
      rw [trunc_prod_zero, pow_zero, one_mul] at h1 h2
      constructor
      -- The bounds follow from the old bounds and 0 ≤ share of a.
      · nlinarith [mul_nonneg hxa0 hP0]
      · nlinarith [mul_nonneg hxa0 (sub_nonneg.mpr hP1)]
    -- t + 1: use the one-wheel step for both the truncated sum and the symmetric sum.
    | succ t =>
      rw [trunc_prod_insert s a ha x t, esymm_insert s a ha x (t + 1)]
      -- Old bounds at t + 1 and at t.
      obtain ⟨h1, h2⟩ := ih (t + 1) hxs
      obtain ⟨h3, h4⟩ := ih t hxs
      -- The new signed error is the old signed error at t + 1 plus (share of a) × the old signed
      -- error at t.
      have key : (-1 : ℝ) ^ (t + 1) * (trunc_prod s x (t + 1) - x a * trunc_prod s x t
            - (1 - x a) * ∏ p ∈ s, (1 - x p))
          = (-1 : ℝ) ^ (t + 1) * (trunc_prod s x (t + 1) - ∏ p ∈ s, (1 - x p))
            + x a * ((-1 : ℝ) ^ t * (trunc_prod s x t - ∏ p ∈ s, (1 - x p))) := by
        ring
      rw [key]
      -- Both bounds follow by adding.
      constructor
      · nlinarith [mul_nonneg hxa0 h3]
      · nlinarith [mul_le_mul_of_nonneg_left h4 hxa0]

/-! ### The power bound -/

/-- **Routine.**

The first two terms of the binomial expansion. -/
theorem pow_add_ge (S y : ℝ) (hS : 0 ≤ S) (hy : 0 ≤ y) (k : ℕ) :
    S ^ (k + 1) + ((k : ℝ) + 1) * y * S ^ k ≤ (S + y) ^ (k + 1) := by
  -- Build up k.
  induction k with
  -- k = 0: S + y ≤ S + y.
  | zero => norm_num
  | succ k ih =>
    -- From k to k + 1: multiply the bound for k by (S + y) and drop non-negative terms.
    have hSk : 0 ≤ S ^ k := pow_nonneg hS k
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hS hy)
    have e1 : S ^ (k + 1 + 1) = S ^ k * S * S := by ring
    have e2 : S ^ (k + 1) = S ^ k * S := by ring
    have e3 : (S + y) ^ (k + 1 + 1) = (S + y) ^ (k + 1) * (S + y) := by ring
    rw [e1, e2, e3]
    rw [e2] at h
    push_cast
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    nlinarith [mul_nonneg hk (mul_nonneg (mul_nonneg hy hy) hSk)]

/-- The claim `esymm_power_bound`. -/
theorem esymm_power_bound_holds : esymm_power_bound := by
  intro W x
  -- Add the wheels one at a time.
  induction W using Finset.induction_on with
  -- No wheels: the 0-th sum is 1 ≤ 1, and the others are 0.
  | empty =>
    intro k _
    cases k with
    | zero => rw [esymm_zero]; simp
    | succ k => rw [esymm_empty_succ]; simp
  -- Adding a wheel a with share at least 0.
  | insert a s ha ih =>
    intro k hx
    -- The other shares are not negative, nor is a's,
    have hxs : ∀ p ∈ s, 0 ≤ x p := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    -- nor their total.
    have hS : 0 ≤ ∑ p ∈ s, x p := Finset.sum_nonneg hxs
    -- Two cases on k.
    cases k with
    -- k = 0: 1 ≤ 1.
    | zero => rw [esymm_zero]; simp
    -- k + 1: the new sum is the old (k + 1)-th sum plus (share of a) × the old k-th sum.
    | succ k =>
      rw [esymm_insert s a ha x k, Finset.sum_insert ha]
      -- Bounds for the old sums at k + 1 and at k.
      have ih1 := ih (k + 1) hxs
      have ih2 := ih k hxs
      -- (k + 1)! = (k + 1) × k!.
      have hF : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hF1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hF2 : (0 : ℝ) < ((k : ℝ) + 1) * (k.factorial : ℝ) := by positivity
      rw [hF1] at ih1 ⊢
      -- Clear the factorials.
      rw [le_div_iff₀ hF2]
      have ih1' := (le_div_iff₀ hF2).mp ih1
      have ih2' := (le_div_iff₀ hF).mp ih2
      -- The first two binomial terms of (S + share of a)^(k + 1) are at least what is needed (lemma
      -- above).
      have hpow := pow_add_ge (∑ p ∈ s, x p) (x a) hS hxa k
      have hk : (0 : ℝ) ≤ ((k : ℝ) + 1) * x a := by positivity
      have h3 := mul_le_mul_of_nonneg_left ih2' hk
      -- Combine.
      have e : x a + ∑ p ∈ s, x p = ∑ p ∈ s, x p + x a := add_comm _ _
      rw [e]
      nlinarith [h3, ih1', hpow]

end RNS.BrunTruncation

#print axioms RNS.BrunTruncation.truncation_error_holds
#print axioms RNS.BrunTruncation.esymm_power_bound_holds
