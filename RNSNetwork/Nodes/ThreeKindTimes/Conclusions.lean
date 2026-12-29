/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.PileUpLock.Conclusions
import Mathlib.Data.Nat.Prime.Defs

/-!
# ThreeKindTimes — team times, prime times and field-size times

Geo's combined method for the Lonely Runner. The runner to be lonely stands
still; the others have the speeds in `S`. Three kinds of time are tried:

* a **team time**: some two or more moving runners are at the same place (the
  pack is split into a team, held together, and the rest);
* a **prime time**: the denominator is a prime (every runner whose speed the
  prime does not divide is off the start);
* a **field-size time**: the denominator is the number of runners (the tight
  sets, one runner per fence post).

The open statement `three_kinds_cover` says that, for speeds with no common
factor, one of these kinds always gives a lonely time; `prime_field_prime_times` says a prime time always does when the
number of runners is prime. Both are stated for speeds with no common factor and were checked by
computer on many such sets (see `formalization.yaml`), which is evidence, not
proof; here they are stated, never claimed. Proved: when a team is together
(`team_together_iff_reference`, `together_with_iff_dvd_gcd_mul`), that sets with no common
factor are enough (`common_factor_reduction`), and that each open statement
gives the lonely-runner statement it is meant to (`three_kinds_cover_step`,
`prime_times_step`).

Original to this project. Proof: `RNSSolutions/ThreeKindTimes.lean`.
-/

namespace RNS.ThreeKindTimes

open RNS.PileUpLock

/-- **A team is together** at the time `k / m`: every two members of `T` are at
the same place, that is, `m` divides the difference of their speeds times `k`. -/
def team_together (T : Finset ℤ) (m : ℕ) (k : ℤ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, (m : ℤ) ∣ (a - b) * k

/-- **A lonely time of one of the three kinds** for the speeds `S`: lonely, and
either a team of at least two runners from `S` is together, or the denominator
is prime, or the denominator is the number of runners. -/
def lonely_kind_time (S : Finset ℤ) (m : ℕ) (k : ℤ) : Prop :=
  lonely_at S m k ∧
    ((∃ T ⊆ S, 2 ≤ T.card ∧ team_together T m k) ∨ m.Prime ∨ m = S.card + 1)

/-- **No common factor**: the only numbers dividing every speed in `S` are `1` and `-1`. -/
def no_common_factor (S : Finset ℤ) : Prop :=
  ∀ q : ℤ, (∀ v ∈ S, q ∣ v) → q ∣ 1

/-- **The three kinds cover** fields of up to `c + 1` runners: every set of at
most `c` distinct nonzero speeds with no common factor has a lonely time of one
of the three kinds. Open; checked by computer on many sets, never claimed. -/
def three_kinds_cover (c : ℕ) : Prop :=
  ∀ S : Finset ℤ, 0 ∉ S → S.card ≤ c → no_common_factor S →
    ∃ m : ℕ, ∃ k : ℤ, lonely_kind_time S m k

/-- **Prime fields use prime times**: when the number of runners is prime, every
set of at most `c` distinct nonzero speeds with no common factor has a lonely
time whose denominator is a prime. Open; checked by computer on many sets, never
claimed. -/
def prime_field_prime_times (c : ℕ) : Prop :=
  ∀ S : Finset ℤ, 0 ∉ S → S.card ≤ c → (S.card + 1).Prime → no_common_factor S →
    ∃ p : ℕ, ∃ k : ℤ, p.Prime ∧ lonely_at S p k

/-- In plain words: A team is together at a time exactly when every member is at the same place
as one chosen member, that is, when the denominator divides each member's speed difference from
that member times the numerator.

**Together, measured from one member.** For a member `a` of the team `T`, the
team is together at `k / m` exactly when every member's speed difference from
`a`, times `k`, is a multiple of `m`. -/
def team_together_iff_reference : Prop :=
  ∀ (T : Finset ℤ) (a : ℤ) (m : ℕ) (k : ℤ), a ∈ T →
    (team_together T m k ↔ ∀ b ∈ T, (m : ℤ) ∣ (b - a) * k)

/-- In plain words: Every member of a team is at the same place as a runner of some reference speed
exactly when the denominator divides the numerator times the greatest common factor of the members'
speed differences from that speed.

**The team rule.** Measured from a speed `a`, all members of `T` are at the same
place as `a` at `k / m` exactly when `m` divides the greatest common factor of
their differences from `a`, times `k`. The reference speed `a` can be any whole number; with `a` a
member of `T` this is the test for the team being together (`team_together_iff_reference`). -/
def together_with_iff_dvd_gcd_mul : Prop :=
  ∀ (T : Finset ℤ) (a : ℤ) (m : ℕ) (k : ℤ),
    (∀ b ∈ T, (m : ℤ) ∣ (b - a) * k) ↔ (m : ℤ) ∣ T.gcd (fun b => b - a) * k

/-- In plain words: If every set of speeds with no common factor, up to a given size, has a lonely
moment, then every set of speeds up to that size has one: divide out the common factor, find the
lonely moment, then cut the lap into that many times more parts.

**Dividing out a common factor.** -/
def common_factor_reduction : Prop :=
  ∀ c : ℕ,
    (∀ S : Finset ℤ, 0 ∉ S → S.card ≤ c → no_common_factor S → has_lonely_time S) →
      lonely_runner_upto c

/-- In plain words: If the three kinds of time cover every set of speeds with no common factor for
fields up to a given size, then the Lonely Runner Conjecture holds for fields up to that size.

**The three kinds give the conjecture.** -/
def three_kinds_cover_step : Prop :=
  ∀ c : ℕ, three_kinds_cover c → lonely_runner_upto c

/-- In plain words: If prime fields up to a given size always have prime-denominator lonely times
for speeds with no common factor, then every set of speeds, up to that size, whose number of runners
is prime has a lonely moment.

**The prime pattern gives the conjecture for prime fields.** -/
def prime_times_step : Prop :=
  ∀ c : ℕ, prime_field_prime_times c →
    ∀ S : Finset ℤ, 0 ∉ S → S.card ≤ c → (S.card + 1).Prime → has_lonely_time S

end RNS.ThreeKindTimes
