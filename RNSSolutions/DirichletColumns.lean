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
copied from `rns_sieve_6.lean`, Part I, with the two columns sharing one
argument.
-/

namespace RNS.DirichletColumns

/-- **Key.** If infinitely many primes leave remainder `r` on division by 6, and every number with
remainder `r` is an entry of the column, then infinitely many entries of that column are prime. -/
private theorem column_primes_infinite (col : ℕ → ℕ) (r : ℕ) (hr : r < 6)
    (hclass : {p : ℕ | Nat.Prime p ∧ p ≡ r [MOD 6]}.Infinite)
    (hcol : ∀ p, p % 6 = r → col (p / 6) = p) : {n : ℕ | (col n).Prime}.Infinite := by
  -- Suppose only finitely many entries were prime.
  by_contra hinf
  rw [Set.not_infinite] at hinf
  -- Every prime with remainder r is a prime entry:
  have hsub : {p : ℕ | Nat.Prime p ∧ p ≡ r [MOD 6]} ⊆ col '' {n : ℕ | (col n).Prime} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    obtain ⟨hprime, hmod⟩ := hp
    unfold Nat.ModEq at hmod
    -- it is the entry at position p / 6.
    have hc : col (p / 6) = p := hcol p (by rw [hmod, Nat.mod_eq_of_lt hr])
    rw [Set.mem_image]
    refine ⟨p / 6, ?_, hc⟩
    simp only [Set.mem_ofPred_eq]
    rw [hc]
    exact hprime
  -- So the primes with remainder r would be finitely many, a contradiction.
  exact hclass ((hinf.image col).subset hsub)

/-- The claim `col_minus_primes_infinite`: remainder 5, with Dirichlet's theorem (Mathlib). -/
theorem col_minus_primes_infinite_holds : col_minus_primes_infinite :=
  column_primes_infinite col_minus 5 (by norm_num)
    (Nat.infinite_setOfPred_prime_and_modEq (by norm_num) (by norm_num))
    (fun p hp => by unfold col_minus; omega)

/-- The claim `col_plus_primes_infinite`: remainder 1, with Dirichlet's theorem (Mathlib). -/
theorem col_plus_primes_infinite_holds : col_plus_primes_infinite :=
  column_primes_infinite col_plus 1 (by norm_num)
    (Nat.infinite_setOfPred_prime_and_modEq (by norm_num) (by norm_num))
    (fun p hp => by unfold col_plus; omega)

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
