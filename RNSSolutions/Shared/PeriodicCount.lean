/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.Nat.Count                          -- `Nat.count_add`, `Nat.count_monotone`
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting a property that repeats with a cycle, shared by several proofs

* `card_filter_Ioc_eq_count`: the positions 1 to `N` with a property, as `Nat.count` of the
  property moved up by one.
* `count_period_add`, `count_period_mul`: a full cycle (or several) followed by a stretch counts
  the cycles plus the stretch.
* `count_bound_real`: up to `N` the count is `N` times one cycle's count over the cycle, off by at
  most one cycle's count.

Used by BrunTwinCount and PatternUpperBound.
-/

namespace RNS.PeriodicCount

/-- **Routine.**

The positions 1 to `N` with a property, counted by `Nat.count` of the
property moved up by one. -/
theorem card_filter_Ioc_eq_count (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ((Finset.Ioc 0 N).filter P).card = Nat.count (fun k => P (k + 1)) N := by
  rw [Nat.count_eq_card_filter_range]
  -- Match m (from 1 to N) with k = m − 1 (from 0 to N − 1).
  apply Finset.card_nbij' (fun m => m - 1) (fun k => k + 1)
  -- m goes to m − 1, which is below N and satisfies the shifted property;
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    have h : m - 1 + 1 = m := by omega
    show m - 1 < N ∧ P (m - 1 + 1)
    refine ⟨by omega, ?_⟩
    rw [h]
    exact h3
  -- k goes back to k + 1, which is between 1 and N;
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨h1, h2⟩ := hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
    show (0 < k + 1 ∧ k + 1 ≤ N) ∧ P (k + 1)
    exact ⟨⟨by omega, by omega⟩, h2⟩
  -- and the two moves undo each other.
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨h1, _⟩, _⟩ := hm
    show m - 1 + 1 = m
    omega
  · intro k _
    show k + 1 - 1 = k
    omega

/-- **Routine.**

A full cycle followed by any stretch counts the cycle plus the stretch. -/
theorem count_period_add (Q : ℕ → Prop) [DecidablePred Q] (d : ℕ)
    (hQ : ∀ k, Q (d + k) ↔ Q k) (N : ℕ) :
    Nat.count Q (d + N) = Nat.count Q d + Nat.count Q N := by
  -- Count up to d and then the next N; the next N behave like the first N because the property
  -- repeats.
  rw [Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
    Finset.filter_congr (fun k _ => hQ k)]

/-- **Routine.**

A number of full cycles followed by a stretch. -/
theorem count_period_mul (Q : ℕ → Prop) [DecidablePred Q] (d : ℕ)
    (hQ : ∀ k, Q (d + k) ↔ Q k) (q r : ℕ) :
    Nat.count Q (q * d + r) = q * Nat.count Q d + Nat.count Q r := by
  -- Build up the number of cycles q.
  induction q with
  | zero => simp
  -- One more cycle adds one cycle's count.
  | succ q ih =>
    rw [show (q + 1) * d + r = d + (q * d + r) by ring, count_period_add Q d hQ, ih]
    ring

/-- **Key.**

**The count of a repeating property.** Up to `N` it is `N` times the
count in one cycle divided by the cycle, off by at most the count in one
cycle. -/
theorem count_bound_real (Q : ℕ → Prop) [DecidablePred Q] (d : ℕ) (hd : 0 < d)
    (hQ : ∀ k, Q (d + k) ↔ Q k) (N : ℕ) :
    |(Nat.count Q N : ℝ) - (N : ℝ) * (Nat.count Q d : ℝ) / (d : ℝ)|
      ≤ (Nat.count Q d : ℝ) := by
  -- N = (N / d) full cycles plus a partial cycle N mod d.
  have hNd : N / d * d + N % d = N := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod N d
  -- So the count is (N / d) × (one cycle's count) + (the partial count).
  have hsplit : Nat.count Q N = N / d * Nat.count Q d + Nat.count Q (N % d) := by
    have h := count_period_mul Q d hQ (N / d) (N % d)
    rw [hNd] at h
    exact h
  -- The partial count is at most one cycle's count.
  have hc : Nat.count Q (N % d) ≤ Nat.count Q d :=
    Nat.count_monotone Q (Nat.mod_lt N hd).le
  have hc' : (Nat.count Q (N % d) : ℝ) ≤ (Nat.count Q d : ℝ) := by exact_mod_cast hc
  -- It is not negative,
  have hc0 : (0 : ℝ) ≤ (Nat.count Q (N % d) : ℝ) := Nat.cast_nonneg _
  -- d is positive,
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  -- and the partial length is at most d.
  have hb : ((N % d : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.mod_lt N hd).le
  have hR0 : (0 : ℝ) ≤ (Nat.count Q d : ℝ) := Nat.cast_nonneg _
  -- So the partial share (N mod d) × (cycle count) / d is between 0 and the cycle count.
  have ht0 : (0 : ℝ) ≤ ((N % d : ℕ) : ℝ) * (Nat.count Q d : ℝ) / (d : ℝ) := by positivity
  have ht1 : ((N % d : ℕ) : ℝ) * (Nat.count Q d : ℝ) / (d : ℝ) ≤ (Nat.count Q d : ℝ) := by
    rw [div_le_iff₀ hdR]
    nlinarith [mul_le_mul_of_nonneg_left hb hR0]
  -- N × (cycle count) / d = (N / d) × (cycle count) + (partial share).
  have hN : (N : ℝ) = ((N / d : ℕ) : ℝ) * (d : ℝ) + ((N % d : ℕ) : ℝ) := by
    exact_mod_cast hNd.symm
  have heq : (N : ℝ) * (Nat.count Q d : ℝ) / (d : ℝ)
      = ((N / d : ℕ) : ℝ) * (Nat.count Q d : ℝ)
        + ((N % d : ℕ) : ℝ) * (Nat.count Q d : ℝ) / (d : ℝ) := by
    rw [hN]
    field_simp <;> ring
  -- Substitute: the error is (partial count) − (partial share), which lies between −(cycle count)
  -- and (cycle count).
  rw [hsplit]
  push_cast
  rw [abs_le]
  constructor <;> linarith

end RNS.PeriodicCount
