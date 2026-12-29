/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.NumberTheory.LSeries.PrimesInAP -- Dirichlet's theorem
import Mathlib.Tactic.NormNum.GCD               -- `norm_num` on coprimality
import RNSNetwork.Nodes.DirichletColumns.Conclusions

/-!
# Proofs for DirichletColumns

Rests on no other node; uses Mathlib's `Nat.infinite_setOfPred_prime_and_modEq`
at modulus 6. Tactic proofs are
copied from `rns_sieve_6.lean`, Part I, with the remainder-class lemmas
inlined.
-/

namespace RNS.DirichletColumns

/-- **Routine.** Dirichlet's theorem (Mathlib): infinitely many primes leave remainder 5 on division
by 6. -/
private theorem minus_class_infinite : {p : ℕ | Nat.Prime p ∧ p ≡ 5 [MOD 6]}.Infinite :=
  Nat.infinite_setOfPred_prime_and_modEq (by norm_num) (by norm_num)

/-- **Routine.** Dirichlet's theorem (Mathlib): infinitely many primes leave remainder 1 on division
by 6. -/
private theorem plus_class_infinite : {p : ℕ | Nat.Prime p ∧ p ≡ 1 [MOD 6]}.Infinite :=
  Nat.infinite_setOfPred_prime_and_modEq (by norm_num) (by norm_num)

/-- The claim `col_minus_primes_infinite`. -/
theorem col_minus_primes_infinite_holds : col_minus_primes_infinite := by
  unfold col_minus_primes_infinite
  -- Suppose only finitely many 6n − 1 entries were prime.
  by_contra hinf
  rw [Set.not_infinite] at hinf
  -- Every prime with remainder 5 is a prime 6n − 1 entry:
  have hsub : {p : ℕ | Nat.Prime p ∧ p ≡ 5 [MOD 6]}
      ⊆ col_minus '' {n : ℕ | (col_minus n).Prime} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    -- take such a prime p;
    obtain ⟨hprime, hmod⟩ := hp
    unfold Nat.ModEq at hmod
    -- it is the entry at position p / 6 (since p = 6(p / 6) + 5).
    have hcol : col_minus (p / 6) = p := by unfold col_minus; omega
    rw [Set.mem_image]
    refine ⟨p / 6, ?_, hcol⟩
    simp only [Set.mem_ofPred_eq]
    rw [hcol]
    exact hprime
  -- So the primes with remainder 5 would be finitely many, contradicting Dirichlet.
  exact minus_class_infinite ((hinf.image col_minus).subset hsub)

/-- The claim `col_plus_primes_infinite`: the same argument with remainder 1. -/
theorem col_plus_primes_infinite_holds : col_plus_primes_infinite := by
  unfold col_plus_primes_infinite
  -- Suppose only finitely many 6n + 1 entries were prime.
  by_contra hinf
  rw [Set.not_infinite] at hinf
  -- Every prime with remainder 1 is a prime 6n + 1 entry:
  have hsub : {p : ℕ | Nat.Prime p ∧ p ≡ 1 [MOD 6]}
      ⊆ col_plus '' {n : ℕ | (col_plus n).Prime} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    obtain ⟨hprime, hmod⟩ := hp
    unfold Nat.ModEq at hmod
    -- it is the entry at position p / 6.
    have hcol : col_plus (p / 6) = p := by unfold col_plus; omega
    rw [Set.mem_image]
    refine ⟨p / 6, ?_, hcol⟩
    simp only [Set.mem_ofPred_eq]
    rw [hcol]
    exact hprime
  -- So the primes with remainder 1 would be finitely many, contradicting Dirichlet.
  exact plus_class_infinite ((hinf.image col_plus).subset hsub)

/-- The claim `col_minus_primes_unbounded`: an infinite set of positions goes past any position. -/
theorem col_minus_primes_unbounded_holds : col_minus_primes_unbounded := by
  intro N
  obtain ⟨n, hn, hNn⟩ := col_minus_primes_infinite_holds.exists_gt N
  exact ⟨n, hNn, hn⟩

/-- The claim `col_plus_primes_unbounded`: the same with remainder 1. -/
theorem col_plus_primes_unbounded_holds : col_plus_primes_unbounded := by
  intro N
  obtain ⟨n, hn, hNn⟩ := col_plus_primes_infinite_holds.exists_gt N
  exact ⟨n, hNn, hn⟩

end RNS.DirichletColumns

#print axioms RNS.DirichletColumns.col_minus_primes_infinite_holds
#print axioms RNS.DirichletColumns.col_plus_primes_infinite_holds
#print axioms RNS.DirichletColumns.col_minus_primes_unbounded_holds
#print axioms RNS.DirichletColumns.col_plus_primes_unbounded_holds
