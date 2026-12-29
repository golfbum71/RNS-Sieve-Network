/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.NumberTheory.PrimeCounting
import RNSNetwork.Vocabulary

/-!
# HensleyRichards — Hardy and Littlewood's two conjectures clash

Hardy and Littlewood (1923) proposed the prime k-tuples conjecture, that every
admissible offset pattern is realized as simultaneous primes infinitely often,
and the second Hardy–Littlewood conjecture, that the prime-counting function is
subadditive. Hensley and
Richards (1973/74) showed the two cannot both hold, given an admissible
pattern that packs more offsets into a window than there are primes up to
that length. (Such patterns exist; one later found by computer search, credited
to T. J. Engelsma, has 447 offsets in a window of length 3159, against 446
primes up to 3159.)

**Both conjectures are open.** This node states them and claims only the
conditional incompatibility, given such a pattern. Exhibiting the explicit
447-offset pattern is not part of this node.

Proof: `RNSSolutions/HensleyRichards.lean`; rests on no other node.
Metadata: `formalization.yaml`.

Source of record: `rns_sieve_6_parts_J_K.lean`, Part J.
-/

namespace RNS.HensleyRichards

/-- **The prime k-tuples conjecture** (Hardy and Littlewood; open, never claimed): every nonempty
admissible offset pattern is realized as simultaneous primes infinitely often. Stated in the
network's own words (`is_admissible`); `DefinitionLinks.prime_tuples_conjecture_iff_primeTuplesConjecture`
proves it is the same open statement as Tau Ceti's `PrimeTuplesConjecture`, which the network keeps
as the outside-source node `AdmissibleTuplesTauCeti`. -/
def prime_tuples_conjecture : Prop :=
  ∀ T : Finset Nat, T.Nonempty → is_admissible T →
    {n : Nat | ∀ t ∈ T, (n + t).Prime}.Infinite

/-- **The second Hardy–Littlewood conjecture** (open, never claimed): the number of primes up to a
sum of two numbers, each at least 2, is at most the sum of the counts up to each. -/
def second_hardy_littlewood_conjecture : Prop :=
  ∀ x y : Nat, 2 ≤ x → 2 ≤ y →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

/-- In plain words: If you can find an admissible pattern that fits inside a window of some length
and has more members than there are primes up to that length, then Hardy and Littlewood's two
conjectures cannot both be true.

**The two conjectures are incompatible.** If an admissible pattern fits in a window of a given
length (at least 2) and has more offsets than there are primes up to that length, the prime
k-tuples conjecture and the second Hardy–Littlewood conjecture cannot both hold. -/
def not_prime_tuples_and_second_hardy_littlewood : Prop :=
  ∀ (T : Finset Nat) (y : Nat), is_admissible T →
    (∀ t ∈ T, t < y) → 2 ≤ y → Nat.primeCounting y < T.card →
      ¬ (prime_tuples_conjecture ∧ second_hardy_littlewood_conjecture)

end RNS.HensleyRichards
