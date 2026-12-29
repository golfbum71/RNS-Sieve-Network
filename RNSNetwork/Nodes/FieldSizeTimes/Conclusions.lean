/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.PileUpLock.Conclusions
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

/-!
# FieldSizeTimes — times with the number of runners as denominator

With the number of runners as the denominator, the track is cut into exactly
that many equal parts, and one part is exactly the loneliness distance. So at
such a time a runner is far enough from the start exactly when it is not at the
start (`field_size_far_iff`), and the runner standing still is lonely exactly
when no speed times the numerator is a multiple of the number of runners
(`field_size_lonely_iff`).

The consecutive speeds 1, 2, … up to one less than the number of runners are
lonely at such a time exactly when the numerator shares no factor with the number
of runners (`consecutive_field`): these are the tight cases, with every runner at
its own fence post. When the number of runners is prime this just says that the
numerator is not a multiple of it (`consecutive_prime_field`). This is the easy
half of Sungkawichai and Trakulthongchai's Remark 3.2 (arXiv 2604.23906). Not proved here: that these are the only lonely times, and
their polynomial method over the remainders for a prime number of runners
(Proposition 4.1).

Proof: `RNSSolutions/FieldSizeTimes.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.FieldSizeTimes

open RNS.PileUpLock

/-- In plain words: When the lap is cut into as many parts as there are runners, a point is far
enough from the start exactly when it is not the start itself.

**One part is the loneliness distance.** With `N` parts to the lap and `N`
runners, a point is far enough from the start exactly when it is not at the
start. -/
def field_size_far_iff : Prop :=
  ∀ (N : ℕ) (y : ℤ), 0 < N → (far N N y ↔ ¬ (N : ℤ) ∣ y)

/-- In plain words: At a time whose denominator is the number of runners (counting the one standing
still), the runner standing still is lonely exactly when no speed times the numerator is a
multiple of that number.

**Lonely at a field-size time.** The runner standing still is lonely at the
time `s / (number of runners)` exactly when no speed times `s` is a multiple of
the number of runners. -/
def field_size_lonely_iff : Prop :=
  ∀ (S : Finset ℤ) (s : ℤ),
    lonely_at S (S.card + 1) s ↔ ∀ v ∈ S, ¬ ((S.card + 1 : ℕ) : ℤ) ∣ v * s

/-- In plain words: When the speeds are 1, 2, ..., k, the runner standing still is lonely at a
numerator over the number of runners, k + 1, exactly when the numerator shares no factor with it.

**Consecutive speeds at a field-size time.** The speeds `1, …, k` are lonely at the time
`s / (k + 1)` exactly when `s` and `k + 1` have no common factor. -/
def consecutive_field : Prop :=
  ∀ (k : ℕ) (s : ℤ),
    lonely_at (Finset.Icc (1 : ℤ) k) (k + 1) s ↔ Int.gcd s ((k + 1 : ℕ) : ℤ) = 1

/-- In plain words: When the number of runners is prime and the speeds are 1, 2, ..., k, the runner
standing still is lonely at a numerator over that prime exactly when the numerator is not a
multiple of the prime.

**Consecutive speeds with a prime number of runners.** If `k + 1` is prime,
the speeds `1, …, k` are lonely at the time `s / (k + 1)` exactly when `s` is
not a multiple of `k + 1`. -/
def consecutive_prime_field : Prop :=
  ∀ (k : ℕ), (k + 1).Prime → ∀ s : ℤ,
    lonely_at (Finset.Icc (1 : ℤ) k) (k + 1) s ↔ ¬ ((k + 1 : ℕ) : ℤ) ∣ s

end RNS.FieldSizeTimes
