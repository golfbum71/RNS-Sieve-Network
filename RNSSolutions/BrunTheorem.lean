/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunTheorem.Conclusions
import RNSNetwork.Nodes.PatternReciprocals.Conclusions
import Mathlib

/-!
# Proofs for BrunTheorem

Imports claims only. The theorem is a step from two claims taken as named
hypotheses: `BrunAnalytic.twin_prime_count_bound` (the twin pairs up to `N` are
at most a constant times `N` over `(log N)^(3/2)`) and
`PatternReciprocals.summable_of_count_bound_rpow` (a count bound of that shape,
with any power above 1, makes the reciprocals summable). The arrows are joined
in `RNSSolutions/Assemble.lean`.

Idea. The twin pairs are the positions `n` with `n` and `n + 2` prime, and
their count up to `N` is exactly `BrunAnalytic`'s count. So the general fact
with the power 3/2 makes `1/n` summable over them; each term `1/n + 1/(n + 2)`
is at most twice `1/n`.
-/

namespace RNS.BrunTheorem

open RNS.BrunTwinBound RNS.BrunAnalytic

/-- The smaller members of the twin prime pairs, as a property of a position. -/
def IsTwinStart (n : ℕ) : Prop := n.Prime ∧ (n + 2).Prime

/-- **Routine.** Each term of the twin reciprocal sum is not negative. -/
theorem twin_reciprocal_nonneg (n : ℕ) : 0 ≤ twin_reciprocal n := by
  unfold twin_reciprocal
  split_ifs <;> positivity

/-- **Routine.** The positions counted by `PatternReciprocals` for the twin starts are
`BrunAnalytic`'s twin pairs. -/
theorem position_count_twin_start (N : ℕ) :
    RNS.PatternReciprocals.position_count IsTwinStart N = twin_prime_count N := by
  unfold RNS.PatternReciprocals.position_count twin_prime_count IsTwinStart
  congr

/-- **Routine.** Each term `1/n + 1/(n + 2)` is at most twice `1/n`. -/
theorem twin_reciprocal_le_two_mul (n : ℕ) :
    twin_reciprocal n ≤ 2 * RNS.PatternReciprocals.reciprocal_of IsTwinStart n := by
  unfold twin_reciprocal RNS.PatternReciprocals.reciprocal_of IsTwinStart
  by_cases hP : n.Prime ∧ (n + 2).Prime
  · rw [if_pos hP, if_pos hP]
    have hn : (0 : ℝ) < n := by exact_mod_cast hP.1.pos
    have h : 1 / ((n : ℝ) + 2) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn (by linarith)
    linarith
  · rw [if_neg hP, if_neg hP]
    norm_num

/-- The claim `brun_theorem` (Brun), from BrunAnalytic's count bound and the general
summability fact of PatternReciprocals with the power 3/2. -/
theorem brun_theorem_step (h_sum : RNS.PatternReciprocals.summable_of_count_bound_rpow)
    (h : twin_prime_count_bound) : brun_theorem := by
  -- The count bound: twin pairs up to N ≤ C N / (log N)^(3/2) from N₀ on.
  obtain ⟨C, N₀, hC⟩ := h
  -- With the power 3/2 > 1, the reciprocals of the twin starts are summable,
  have hs : Summable (RNS.PatternReciprocals.reciprocal_of IsTwinStart) :=
    h_sum IsTwinStart (3 / 2) (by norm_num)
      ⟨C, N₀, fun N hN => by rw [position_count_twin_start]; exact hC N hN⟩
  -- and each twin term is at most twice such a reciprocal.
  exact Summable.of_nonneg_of_le twin_reciprocal_nonneg twin_reciprocal_le_two_mul
    (hs.mul_left 2)

end RNS.BrunTheorem

#print axioms RNS.BrunTheorem.brun_theorem_step
