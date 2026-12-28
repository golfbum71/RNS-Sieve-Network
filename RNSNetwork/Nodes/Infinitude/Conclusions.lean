/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# Infinitude — two independent proofs that primes never run out

The same fact, proved two different ways. First, Euclid's argument using the
combined cycle plus one. Second, a counting argument: every number is a square
times a square-free number. If a fixed finite set of wheels held every prime,
each square-free number would be at most the combined cycle M, and each number
up to (M + 2)² would be the square of a number up to M + 2 times one of those.
There are too few such pairs to make them all.

Proof: `RNSSolutions/Infinitude.lean`; rests on no other node. Metadata:
`formalization.yaml`.

Source of record: `rns_sieve_6.lean` (`rns_primes_unbounded`,
`rns_wheel_supply_cannot_be_finite`).
-/

namespace RNS.Infinitude

/-- In plain words: However big a number you pick, there is a prime at least that big.

**Euclid's theorem.** At or above every bound there is a prime. -/
def euclid_primes_unbounded : Prop :=
  ∀ limit : Nat, ∃ p, p.Prime ∧ limit ≤ p

/-- In plain words: No number has all the primes below it.

**No bound exceeds every prime.** The same fact as Euclid's theorem in its other
form, proved independently by counting pairs of a square and a square-free
number. -/
def squarefree_primes_unbounded : Prop :=
  ∀ limit : Nat, ¬ ∀ p, p.Prime → p < limit

end RNS.Infinitude
