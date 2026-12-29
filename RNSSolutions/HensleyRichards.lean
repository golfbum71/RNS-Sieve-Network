/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.HensleyRichards.Conclusions

/-!
# Proof for HensleyRichards

Rests on no other node. Tactic proofs are copied from
`rns_sieve_6_parts_J_K.lean`, Part J (reported clean by `#print axioms`).

Idea: the prime k-tuples conjecture, applied to the dense pattern, gives a starting number
past 3 at which every offset lands on a prime; those primes all sit in a
window of the given length, so the prime count across the window exceeds the
count up to the window length, contradicting the second Hardy–Littlewood conjecture.
-/

namespace RNS.HensleyRichards

/-- **Step.** If a set of primes all lie in the window just above `x` of length `y`, then the primes
up to `x` plus those primes are at most the primes up to `x + y`. -/
private theorem primeCounting_add_ge_of_primes_in_window
    (x y : Nat) (S : Finset Nat)
    (hS : ∀ p ∈ S, p.Prime ∧ x < p ∧ p ≤ x + y) :
    Nat.primeCounting x + S.card ≤ Nat.primeCounting (x + y) := by
  -- The primes up to x are among the primes up to x + y.
  have hmono : Nat.primesLE x ⊆ Nat.primesLE (x + y) :=
    Nat.primesLE_mono (Nat.le_add_right x y)
  -- The given primes are among the primes up to x + y but not up to x.
  have hSsub : S ⊆ Nat.primesLE (x + y) \ Nat.primesLE x := by
    intro p hp
    have h := hS p hp
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    refine ⟨⟨h.2.2, h.1⟩, ?_⟩
    rintro ⟨hle, -⟩
    omega
  -- So their number is at most (primes up to x + y) minus (primes up to x).
  have hcard_le : S.card ≤ (Nat.primesLE (x + y) \ Nat.primesLE x).card :=
    Finset.card_le_card hSsub
  -- The two lists of primes: (up to x + y but not up to x) and (up to x) make up all of them.
  have hcard := Finset.card_sdiff_add_card_eq_card hmono
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcard
  omega

/-- The claim `not_prime_tuples_and_second_hardy_littlewood` (Hensley and Richards): a dense enough
admissible pattern rules out believing both conjectures. -/
theorem not_prime_tuples_and_second_hardy_littlewood_holds :
    not_prime_tuples_and_second_hardy_littlewood := by
  unfold not_prime_tuples_and_second_hardy_littlewood
  -- Take the pattern, the window length `y`, and the facts about them.
  intro T y hTadm hTwin hy2 hTcount
  -- The pattern has more members than the primes up to y, so it is not empty.
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  -- Suppose both conjectures held.
  rintro ⟨hA, hB⟩
  -- The prime k-tuples conjecture gives infinitely many starts where the whole pattern is prime;
  -- pick one at 3 or later.
  obtain ⟨n, hnS, hn3⟩ :=
    (hA T hTne hTadm).exists_notMem_finset (Finset.range 3)
  have hn3' : 3 ≤ n := by simpa [Finset.mem_range] using hn3
  have hnS' : ∀ t ∈ T, (n + t).Prime := by simpa using hnS
  -- Let x be one less than that start.
  set x := n - 1 with hx_def
  have hx2 : 2 ≤ x := by omega
  -- Shift the pattern to the start: these are the pattern's primes.
  set S : Finset Nat := T.image (fun t => n + t) with hS_def
  -- Shifting does not merge members,
  have hinj : Function.Injective (fun t : Nat => n + t) := by
    intro a b hab
    simp only at hab
    omega
  -- so there are as many primes as members.
  have hS_card : S.card = T.card := by
    rw [hS_def]; exact Finset.card_image_of_injective T hinj
  -- Each shifted member is prime and lies in the window from x up to x + y.
  have hS_spec : ∀ p ∈ S, p.Prime ∧ x < p ∧ p ≤ x + y := by
    intro p hp
    rw [hS_def, Finset.mem_image] at hp
    obtain ⟨t, htT, hteq⟩ := hp
    have hteq' : n + t = p := by simpa using hteq
    have htlt : t < y := hTwin t htT
    have hpprime : p.Prime := by rw [← hteq']; exact hnS' t htT
    refine ⟨hpprime, ?_, ?_⟩ <;> omega
  -- So the primes up to x + y are at least the primes up to x plus the pattern's size.
  have hge := primeCounting_add_ge_of_primes_in_window x y S hS_spec
  rw [hS_card] at hge
  -- The second Hardy–Littlewood conjecture says the window above x holds at most as many primes as the first y numbers.
  have hble := hB x y hx2 hy2
  -- But the pattern has more members than the primes up to y: contradiction.
  omega

end RNS.HensleyRichards

#print axioms RNS.HensleyRichards.not_prime_tuples_and_second_hardy_littlewood_holds
