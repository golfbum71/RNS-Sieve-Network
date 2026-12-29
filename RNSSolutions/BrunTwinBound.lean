/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunTwinBound.Conclusions
import Mathlib.Algebra.BigOperators.Ring.Finset            -- `Finset.mul_sum`, `Nat.cast_prod`
import Mathlib.Algebra.Order.BigOperators.Group.Finset     -- `Finset.sum_le_sum`
import Mathlib.Algebra.Ring.Parity                         -- `Even.neg_one_pow`
import Mathlib.Data.Nat.Prime.Basic                        -- `Nat.Prime.dvd_mul`
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Proofs for BrunTwinBound

Imports claims only, never other nodes' proofs. The bound is a step from
`BrunPureSieve.twin_bonferroni_upper`, `BrunTwinCount.twin_multiples_count`
and `BrunTruncation.truncation_error`, taken as named hypotheses; the arrows
are joined in `RNSSolutions/Assemble.lean`. The link to twin primes rests on
no other node.

Idea. Term by term, plus or minus the count of twin multiples of a set of
wheels is at most plus or minus `N` times the product of their twin shares,
plus the number of twin roots, because the count is within that number of
`N` times the product. Summing, the stopped inclusion–exclusion for the
counts is at most `N` times the stopped sum of products of shares plus the
total of the twin roots. At an even stopping point the stopped sum of
products is at most the full product plus the sum over the sets of one more
wheel.
-/

namespace RNS.BrunTwinBound

open RNS.BrunPureSieve RNS.BrunTwinCount RNS.BrunTruncation

/-- **Routine.**

The twin roots over the product is the product of the twin shares. -/
theorem twin_g_prod (D : Finset ℕ) :
    ((twin_rho D : ℕ) : ℝ) / ((D.prod id : ℕ) : ℝ) = ∏ p ∈ D, twin_g p := by
  -- Write both sides as products over the set.
  unfold twin_rho twin_g
  rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
  -- The cast of the twin root counts (1 at 2, else 2) matches the real numbers.
  have e1 : ∏ x ∈ D, (((if x = 2 then 1 else 2 : ℕ)) : ℝ)
      = ∏ x ∈ D, (if x = 2 then (1 : ℝ) else 2) :=
    Finset.prod_congr rfl (fun p _ => by split_ifs <;> simp)
  -- What is left differs only by `id` on the wheels.
  rw [e1]
  simp only [id_eq]

/-- **Routine.** Each twin share is not negative (it is 1/2 at the wheel 2 and 2/p elsewhere). -/
theorem twin_g_nonneg (p : ℕ) : 0 ≤ twin_g p := by
  unfold twin_g
  split_ifs <;> positivity

/-- **Routine.** Each twin share of a prime wheel is at most 1: 1 ≤ 2 at p = 2, and 2 ≤ p
otherwise. -/
theorem twin_g_le_one (p : ℕ) (hp : p.Prime) : twin_g p ≤ 1 := by
  -- p is at least 2.
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  unfold twin_g
  rw [div_le_one (show (0 : ℝ) < (p : ℝ) by linarith)]
  split_ifs <;> linarith

/-- The claim `twin_sifted_bound`, from Brun's Bonferroni bound for twins, the twin multiples count
and the truncation error. -/
theorem twin_sifted_bound_step (hbon : twin_bonferroni_upper) (hcount : twin_multiples_count)
    (htr : truncation_error) : twin_sifted_bound := by
  -- Take the wheels, N and an even cut-off t.
  intro W N t hW ht
  -- Every twin share is between 0 and 1.
  have hg : ∀ p ∈ W, 0 ≤ twin_g p ∧ twin_g p ≤ 1 := fun p hp => ⟨twin_g_nonneg p, twin_g_le_one p (hW p hp)⟩
  -- Bonferroni: stopping at an even number of wheels overcounts, so the survivors are at most the
  -- truncated count.
  have h1 := hbon W N t hW ht
  have h1' : ((sifted W (fun n => n * (n + 2)) N).card : ℝ)
      ≤ ((truncated_count_fn W (fun n => n * (n + 2)) N t : ℤ) : ℝ) := by
    exact_mod_cast h1
  -- The truncated count is at most N × (truncated product) + (sum of twin roots over the sets
  -- used):
  have hT : ((truncated_count_fn W (fun n => n * (n + 2)) N t : ℤ) : ℝ)
      ≤ (N : ℝ) * trunc_prod W twin_g t
        + ∑ D ∈ W.powerset.filter (fun D => D.card ≤ t), ((twin_rho D : ℕ) : ℝ) := by
    unfold truncated_count_fn trunc_prod
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    -- compare term by term;
    apply Finset.sum_le_sum
    intro D hD
    -- each set used is a set of wheels, so of primes,
    have hDW : D ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
    have hDp : ∀ p ∈ D, p.Prime := fun p hp => hW p (hDW hp)
    -- and its multiple count is N × (its twin share) up to an error of its twin roots;
    have hc := hcount D N hDp
    rw [← twin_g_prod D]
    rw [abs_le, mul_div_assoc] at hc
    -- whichever the sign, the term is within the bound.
    rcases neg_one_pow_eq_or ℝ D.card with h | h <;> rw [h] <;> nlinarith [hc.1, hc.2]
  -- Truncation error: the truncated product is at most the full product plus the next elementary
  -- symmetric sum.
  have hE := (htr W twin_g t hg).2
  rw [Even.neg_one_pow ht, one_mul] at hE
  -- N is not negative,
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  -- so multiply the truncation bound by N.
  have h3 := mul_le_mul_of_nonneg_left
    (show trunc_prod W twin_g t ≤ ∏ p ∈ W, (1 - twin_g p) + esymm_k W twin_g (t + 1) by linarith)
    hN
  -- Chain the three bounds.
  linarith

/-- The claim `twin_count_le_sifted`. -/
theorem twin_count_le_sifted_holds : twin_count_le_sifted := by
  intro L N
  -- The twin prime pairs up to N are the n from 1 to N with n and n + 2 prime.
  unfold twin_prime_count
  -- Each such n is either below L or a twin survivor of the wheels below L:
  have hsub : (Finset.Ioc 0 N).filter (fun n => n.Prime ∧ (n + 2).Prime) ⊆
      Finset.range L ∪ sifted (active_primes L) (fun n => n * (n + 2)) N := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnI, hp, hp2⟩ := hn
    rw [Finset.mem_union]
    -- if n < L, it is in the first set;
    by_cases hL : n < L
    · left
      exact Finset.mem_range.mpr hL
    -- otherwise no wheel below L divides n(n + 2):
    · right
      unfold sifted
      rw [Finset.mem_filter]
      refine ⟨hnI, ?_⟩
      -- such a wheel would divide n or n + 2,
      intro q hq hdvd
      unfold active_primes at hq
      rw [Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨hqL, hqp⟩ := hq
      have hdvd' : q ∣ n * (n + 2) := hdvd
      rcases (Nat.Prime.dvd_mul hqp).mp hdvd' with h | h
      -- so it would equal n or n + 2 (both prime),
      · have := (Nat.prime_dvd_prime_iff_eq hqp hp).mp h
        -- but the wheel is below L ≤ n.
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hqp hp2).mp h
        omega
  -- So the count is at most the size of the union,
  calc ((Finset.Ioc 0 N).filter (fun n => n.Prime ∧ (n + 2).Prime)).card
      ≤ (Finset.range L ∪ sifted (active_primes L) (fun n => n * (n + 2)) N).card :=
        Finset.card_le_card hsub
    -- which is at most the sum of the sizes,
    _ ≤ (Finset.range L).card + (sifted (active_primes L) (fun n => n * (n + 2)) N).card :=
        Finset.card_union_le _ _
    -- and the first set has L members.
    _ = L + (sifted (active_primes L) (fun n => n * (n + 2)) N).card := by
        rw [Finset.card_range]

end RNS.BrunTwinBound

#print axioms RNS.BrunTwinBound.twin_sifted_bound_step
#print axioms RNS.BrunTwinBound.twin_count_le_sifted_holds
