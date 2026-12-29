/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Tactic.NormNum.Prime
import RNSNetwork.Nodes.InadmissibleOccurrences.Conclusions

/-!
# Proofs for InadmissibleOccurrences

Imports claims only, never other nodes' proofs. Both claims are proved
directly from the definition of `w`; the second uses the first.
-/

namespace RNS.InadmissibleOccurrences

/-- **A covered wheel forces its prime into every occurrence**, proved. The
pattern's remainders fill the whole wheel, so one of them is the position that
makes `n + t` a multiple of `p`; a prime multiple of `p` is `p`. -/
theorem inadmissible_occurrence_contains_prime_holds : inadmissible_occurrence_contains_prime := by
  -- Take the pattern, the prime wheel `p` (fully covered) and a start `n` where every member is
  -- prime.
  intro T p n hp hw hprime
  -- The pattern's remainders all lie in 0, 1, ..., p − 1.
  have hsub : T.image (fun t => t % p) ⊆ Finset.range p := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  -- They fill that whole range: same size (the wheel is covered) and a subset.
  have heq : T.image (fun t => t % p) = Finset.range p := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_range]
    unfold w at hw
    omega
  -- In particular the position (p − remainder of n) is hit by some member's remainder.
  have hmem : (p - n % p) % p ∈ T.image (fun t => t % p) := by
    rw [heq]
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
  -- Call that member `t`; it is the member we want.
  obtain ⟨t, ht, htm⟩ := Finset.mem_image.mp hmem
  refine ⟨t, ht, ?_⟩
  -- `p` divides n + t: the remainders of n and t add up to p (or both are 0).
  have hdvd : p ∣ n + t := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, htm]
    have hlt := Nat.mod_lt n hp.pos
    -- If n is a multiple of p, the member's remainder is 0 too;
    rcases Nat.eq_zero_or_pos (n % p) with h0 | h0
    · simp [h0]
    -- otherwise remainder of n plus (p − remainder of n) = p, which leaves 0.
    · rw [Nat.mod_eq_of_lt (by omega : p - n % p < p), Nat.add_sub_cancel' (by omega),
        Nat.mod_self]
  -- n + t is prime and a multiple of p, so it equals p.
  exact (((hprime t ht).eq_one_or_self_of_dvd p hdvd).resolve_left hp.one_lt.ne').symm

/-- **The gap block 2, 4, 2, 4, 2 occurs once**, proved. The offsets cover all
five positions on the wheel of size 5, so some member is 5; only the start 5
works (the start 3 would make 9 a member). -/
theorem gap_block_24242_unique_holds : gap_block_24242_unique := by
  -- Take a start where all six numbers are prime.
  intro n h0 h2 h6 h8 h12 h14
  -- The offsets 0, 2, 6, 8, 12, 14 leave remainders 0, 2, 1, 3, 2, 4 on division by 5: every
  -- position is covered.
  have hw : w ({0, 2, 6, 8, 12, 14} : Finset Nat) 5 = 5 := by decide
  -- Collect the six primality facts into one statement about the pattern.
  have hall : ∀ t ∈ ({0, 2, 6, 8, 12, 14} : Finset Nat), (n + t).Prime := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using h0
    · exact h2
    · exact h6
    · exact h8
    · exact h12
    · exact h14
  -- By the claim above, one of the six numbers is 5 itself.
  obtain ⟨t, ht, hnt⟩ :=
    inadmissible_occurrence_contains_prime_holds _ 5 n (by norm_num) hw hall
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  -- Check which one:
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  -- n = 5 is the answer;
  · omega
  -- n + 2 = 5 would make n = 3, but then n + 6 = 9 is not prime;
  · have h3 : n = 3 := by omega
    subst h3
    norm_num at h6
  -- the other members cannot equal 5 with n at least 2.
  all_goals omega

end RNS.InadmissibleOccurrences

#print axioms RNS.InadmissibleOccurrences.inadmissible_occurrence_contains_prime_holds
#print axioms RNS.InadmissibleOccurrences.gap_block_24242_unique_holds
