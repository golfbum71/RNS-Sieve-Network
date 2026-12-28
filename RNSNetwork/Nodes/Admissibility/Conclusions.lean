/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# Admissibility — which offset patterns no wheel rules out

An offset pattern is admissible when no wheel is completely covered by it.
This node records four facts about that test: it only ever needs checking at
the wheels no larger than the number of offsets; the twin pattern {0, 2}
passes; the pattern {0, 2, 4} fails at the wheel of size 3; and an evenly
spaced run with a nonzero spacing passes exactly when every wheel up to its
length divides the spacing (the Lagrange–Waring condition).

Proof: `RNSSolutions/Admissibility.lean`. Metadata: `formalization.yaml`.
Source of record: `rns_sieve_6.lean`, Part B Step 1
(there named `admissible_of_large_primes`, the `{0, 2}` example,
`admissible_zero_two_four_false`) and Part D (`ap_offsets_admissible_iff`).
-/

namespace RNS.Admissibility

/-- In plain words: To decide whether a pattern of offsets you pick passes the admissibility test (no
wheel has all its positions covered), you only need to look at the wheels no bigger than the number
of offsets; any bigger wheel always has a free position left over.

**Only the small wheels need checking.** If no wheel no larger than the
number of offsets is completely covered, the pattern is admissible: a larger
wheel has more positions than the pattern has offsets, so it can never be
covered. -/
def admissible_of_small_primes : Prop :=
  ∀ T : Finset Nat, (∀ p, p.Prime → p ≤ T.card → w T p < p) → is_admissible T

/-- In plain words: The twin pattern (a number and the number two above it) never fills up every
position of any wheel, so no wheel rules it out.

**The twin pattern is admissible.** The offsets {0, 2} never cover every
position of any wheel. -/
def zero_two_admissible : Prop :=
  is_admissible ({0, 2} : Finset Nat)

/-- In plain words: The pattern of three numbers each two apart fills all three positions of the
wheel of size 3, so one of the three is always a multiple of 3 and the pattern cannot repeat
forever among primes.

**The pattern {0, 2, 4} is not admissible.** It covers all three
positions of the wheel of size 3, so one of any three such numbers is always
a multiple of 3. -/
def zero_two_four_not_admissible : Prop :=
  ¬ is_admissible ({0, 2, 4} : Finset Nat)

/-- In plain words: An evenly spaced run of numbers, with a nonzero spacing and a length you
choose, is never ruled out by any wheel (passes the admissibility test) exactly when every prime up
to the run's length divides the spacing. Whether such runs of primes really go on forever is the open prime
k-tuples conjecture.

**The Lagrange–Waring condition, for patterns.** This is about the offsets alone; the classical
theorem, about runs of actual primes, is `ap_prime_run_forces_divisibility` in
`ShieldCertificates`. The spacing is nonzero, as in the classical theorem, where
the terms increase. For a nonzero spacing, the pattern of
an evenly spaced run passes the admissibility test exactly when every prime
no larger than the run length divides the spacing. -/
def ap_offsets_admissible_iff : Prop :=
  ∀ d k : Nat, d ≠ 0 →
    (is_admissible (ap_offsets d k) ↔ ∀ p, p.Prime → p ≤ k → p ∣ d)

end RNS.Admissibility
