/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.NumberTheory.LegendreSymbol.Basic   -- `legendreSym`

/-!
# BrocardPhases — what the square start fixes, and the exact error term

The window is the numbers strictly between a base prime's square and the next
prime's square. A slot is the base prime's square plus an offset.

Letters used in the statements:

* `p` — the base prime; `P` — the next prime;
* `q`, `q₁`, `q₂` — wheels; `d` — how far a wheel is below the base prime;
* `k` — the offset of a slot from the base prime's square;
* `j` — a whole number whose square is the offset;
* `m` — the remaining factor of a slot two wheels share;
* `S` — a set of the primes up to the base prime (2 and 3 included).

Five exact facts and one exact identity.

* **Hit rule.** A wheel divides the base prime's square plus an offset exactly
  when it divides the distance squared plus the offset.
* **Residue condition.** A wheel that hits a slot makes minus the offset a
  square on that wheel (Legendre symbol 1 when the wheel does not divide the
  offset). Special case: a wheel one less than a multiple of 4 (3 mod 4) never
  hits a slot whose offset is a square, unless it divides both the base prime
  and the square root of the offset.
* **Slot classes.** The slot is on the 6n±1 tracks exactly when the offset
  leaves 0 or 4 on division by 6; and the slot leaves one more than the
  offset on division by 24.
* **Collision floor.** If two wheels share a slot above the base prime's
  square, and every prime factor of the remaining factor is at least the first
  wheel, then the first wheel squared times the second is at most the slot, so
  below the window's top.
* **Step C identity.** The number of primes in the window equals the main
  term (the window length, less one, times the product over the primes up to
  the base prime of one minus its reciprocal) minus the phase error: a signed
  sum, over every set of those primes, of the remainder of the next prime's
  square minus one, less the remainder of the base prime's square, both on
  division by the product of the set, over that product.
* **Brocard at one base prime.** The window holds at least four primes exactly
  when the phase error is at most the main term minus 4.
* **Large-gap windows.** A window longer than four times 22/25 of the next
  prime times the logarithm of its square, plus 4, holds at least four primes,
  given the Carneiro–Milinovich–Soundararajan bound and the Riemann
  hypothesis (both named hypotheses).

**On the 6n±1 tracks.** The same identity, counted one track at a time with
wheels from 5 up:

* **Track slots.** The window has (next square − base square)/6 slots on the
  6n−1 track and one fewer on the 6n+1 track (the next square ends that
  track's run).
* **Two tracks.** The window's primes are its 6n+1 primes plus its 6n−1 primes.
* **Track Step C identity.** The primes on one track number exactly that
  track's slots times the product over the wheels from 5 to the base prime of
  one minus the reciprocal, minus the track error: a signed sum, over every
  set of those wheels, of the track's slots over the set's product less the
  number of track slots the product covers. The empty set's term is zero.
* **Brocard at one base prime, by tracks.** The window holds at least four
  primes exactly when the two track errors together are at most the two main
  terms together minus 4.

Nothing here bounds the phase error or the track errors.

Proof: `RNSSolutions/BrocardPhases.lean`. Metadata: `formalization.yaml`.
Notes: `docs/BROCARD_NOTES.md`.
-/

namespace RNS.BrocardPhases

/-- In plain words: A wheel q divides (q + d)² + k exactly when it divides d² + k: only the distance
d past the wheel matters.

**Hit rule.** A wheel `q` at distance `d` below the base prime `q + d`
divides the base prime's square plus `k` exactly when it divides `d` squared
plus `k`. -/
def hit_rule : Prop :=
  ∀ q d k : ℕ, q ∣ (q + d) ^ 2 + k ↔ q ∣ d ^ 2 + k

/-- In plain words: If a prime wheel q divides p² + k, then minus the offset k is a square on that
wheel.

**Residue condition.** If a prime wheel `q` divides `p` squared plus `k`,
then minus `k` is a square on the wheel of `q`. -/
def residue_condition : Prop :=
  ∀ q p k : ℕ, q.Prime → q ∣ p ^ 2 + k → IsSquare (-(k : ZMod q))

/-- In plain words: If the prime wheel q divides p² + k but not k, then the Legendre symbol of minus
k at q is 1.

**Residue condition, Legendre symbol form.** If a prime wheel `q` divides
`p` squared plus `k` and does not divide `k`, the Legendre symbol of minus `k`
at `q` is 1. -/
def residue_legendre : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (p k : ℕ), q ∣ p ^ 2 + k → ¬ q ∣ k →
    legendreSym q (-(k : ℤ)) = 1

/-- In plain words: A prime wheel leaving 3 on division by 4 that divides p² + j² must divide both p
and j; so it never hits a slot whose offset is a square j² unless it divides j (and p).

**Square offsets.** A prime wheel `q` leaving 3 on division by 4 that
divides `p` squared plus `j` squared divides both `p` and `j`. -/
def two_square_slots : Prop :=
  ∀ q p j : ℕ, q.Prime → q % 4 = 3 → q ∣ p ^ 2 + j ^ 2 → q ∣ p ∧ q ∣ j

/-- In plain words: For a base prime p from 5 on, the slot p² + k is on the 6n±1 tracks exactly when
the offset k leaves 0 or 4 on division by 6.

**Slot classes.** For a prime `p` from 5 on, `p` squared plus `k` is on
the 6n±1 tracks (divisible by neither 2 nor 3) exactly when `k` leaves 0 or 4
on division by 6. -/
def slot_classes : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ p →
    (((p ^ 2 + k) % 2 ≠ 0 ∧ (p ^ 2 + k) % 3 ≠ 0) ↔ (k % 6 = 0 ∨ k % 6 = 4))

/-- In plain words: For a base prime p from 5 on, p² + k leaves the same remainder on division by 24
as k + 1 (because p² leaves 1).

**Slots on the cycle of 24.** For a prime `p` from 5 on, `p` squared plus
`k` leaves the same remainder on division by 24 as `k + 1`. -/
def slot_mod_24 : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ p → (p ^ 2 + k) % 24 = (k + 1) % 24

/-- In plain words: If two wheels q₁ ≤ q₂ (both at most p) hit the same slot q₁ q₂ m above p² and
below N, and every prime factor of m is at least q₁, then q₁² q₂ is below N.

**Collision floor.** Let wheels `q₁` and `q₂`, both at most `p`, share the
slot `q₁ * q₂ * m`, above `p` squared and below `N`, where every prime factor
of `m` is at least `q₁`. Then `q₁` squared times `q₂` is below `N`. -/
def collision_floor : Prop :=
  ∀ p N q₁ q₂ m : ℕ, q₁.Prime → q₁ ≤ p → q₂ ≤ p →
    (∀ r : ℕ, r.Prime → r ∣ m → q₁ ≤ r) →
    p ^ 2 < q₁ * q₂ * m → q₁ * q₂ * m < N → q₁ * q₁ * q₂ < N

/-- The primes up to `p`, 2 and 3 included. -/
def small_primes (p : ℕ) : Finset ℕ :=
  (Finset.range (p + 1)).filter Nat.Prime

/-- The number of primes strictly between `p` squared and `P` squared. -/
def window_primes (p P : ℕ) : ℕ :=
  ((Finset.Ioo (p ^ 2) (P ^ 2)).filter Nat.Prime).card

/-- The main term: the window length less one (`P` squared minus 1 minus `p`
squared) times the product, over the primes up to `p`, of one minus the
reciprocal. -/
def main_term (p P : ℕ) : ℚ :=
  ((P ^ 2 - 1 - p ^ 2 : ℕ) : ℚ) * ∏ q ∈ small_primes p, (1 - 1 / (q : ℚ))

/-- The phase error: over every set `S` of the primes up to `p`, with sign
`(-1)` to the size of `S`, the remainder of `P` squared minus 1, less the
remainder of `p` squared, both on division by the product of `S`, over that
product. -/
def phase_error (p P : ℕ) : ℚ :=
  ∑ S ∈ (small_primes p).powerset, (-1 : ℚ) ^ S.card *
    ((((P ^ 2 - 1) % S.prod id : ℕ) : ℚ) - ((p ^ 2 % S.prod id : ℕ) : ℚ)) / ((S.prod id : ℕ) : ℚ)

/-- In plain words: For consecutive primes p < P, the number of primes in the window between p² and
P² equals exactly the main term (window length less one times the product of 1 − 1/q over primes
q up to p) minus the phase error.

**Step C identity.** For a prime `p` and `P` above it with no prime
strictly between, the primes strictly between `p` squared and `P` squared
number exactly the main term minus the phase error. -/
def step_c_identity : Prop :=
  ∀ p P : ℕ, p.Prime → p < P → (∀ r : ℕ, r.Prime → r < P → r ≤ p) →
    (window_primes p P : ℚ) = main_term p P - phase_error p P

/-- In plain words: For a prime p and the next prime P, the window between p² and P² holds at least four
primes exactly when the phase error is at most the main term minus 4.

**Brocard at one base prime, as one inequality.** Under the same
conditions, the window holds at least four primes exactly when the phase
error is at most the main term minus 4. -/
def brocard_at_iff : Prop :=
  ∀ p P : ℕ, p.Prime → p < P → (∀ r : ℕ, r.Prime → r < P → r ≤ p) →
    (4 ≤ window_primes p P ↔ phase_error p P ≤ main_term p P - 4)

/-- In plain words: Assuming the cited Carneiro–Milinovich–Soundararajan prime gap bound (which
rests on the Riemann hypothesis): a window longer than 4 × (22/25 × P × log P²) + 4 holds at
least four primes.

**Large-gap windows.** For a prime `p` and any `P` above it: if the
window from `p` squared to `P` squared is longer than four times
(22/25 · `P` · log of `P` squared), plus 4, it holds at least four primes. -/
def large_gap_windows : Prop :=
  ∀ p P : ℕ, p.Prime → p < P →
    4 * ((22 / 25 : ℝ) * P * Real.log ((P : ℝ) ^ 2)) + 4 < ((P ^ 2 - p ^ 2 : ℕ) : ℝ) →
    4 ≤ window_primes p P

/-! ### The same count on the 6n±1 tracks -/

/-- The wheels: the primes from 5 up to `p`. -/
def wheels (p : ℕ) : Finset ℕ := ((small_primes p).erase 2).erase 3

/-- The slots of track `r` in the window (`r` = 5 for 6n−1, 1 for 6n+1): the
numbers strictly between `p` squared and `P` squared leaving `r` on division
by 6. -/
def column_slots (p P r : ℕ) : ℕ :=
  ((Finset.Ioo (p ^ 2) (P ^ 2)).filter (fun k => k % 6 = r)).card

/-- The track-`r` slots in the window that `n` covers, counted by multiplier:
the `m` with `n * m` above `p` squared, at most `P` squared minus 1, and on
track `r`. -/
def column_hits (p P r n : ℕ) : ℕ :=
  ((Finset.Ioc (p ^ 2 / n) ((P ^ 2 - 1) / n)).filter (fun m => (n * m) % 6 = r)).card

/-- The primes of track `r` in the window. -/
def column_primes (p P r : ℕ) : ℕ :=
  ((Finset.Ioo (p ^ 2) (P ^ 2)).filter (fun k => k.Prime ∧ k % 6 = r)).card

/-- The track's main term: its slots times the product, over the wheels from
5 to `p`, of one minus the reciprocal. -/
def column_main (p P r : ℕ) : ℚ :=
  (column_slots p P r : ℚ) * ∏ q ∈ wheels p, (1 - 1 / (q : ℚ))

/-- The track error: over every set `S` of the wheels from 5 to `p`, with sign
`(-1)` to the size of `S`, the track's slots over the product of `S`, less the
track slots that product covers. -/
def column_error (p P r : ℕ) : ℚ :=
  ∑ S ∈ (wheels p).powerset, (-1 : ℚ) ^ S.card *
    ((column_slots p P r : ℚ) / ((S.prod id : ℕ) : ℚ) - (column_hits p P r (S.prod id) : ℚ))

/-- In plain words: For primes 5 ≤ p < P, the window has (P² − p²)/6 slots on the 6n − 1 track and
one fewer on the 6n + 1 track.

**Track slots.** For primes `p` from 5 on and `P` above it, the window has
(`P` squared − `p` squared)/6 slots on the 6n−1 track and one fewer on the
6n+1 track. -/
def column_slot_count : Prop :=
  ∀ p P : ℕ, p.Prime → P.Prime → 5 ≤ p → p < P →
    column_slots p P 5 = (P ^ 2 - p ^ 2) / 6 ∧ column_slots p P 1 = (P ^ 2 - p ^ 2) / 6 - 1

/-- In plain words: Every track slot in the window is counted by the divisor 1, so the empty set's
term in the track error is zero.

**The empty set's term.** The track slots covered by 1 are all of them. -/
def empty_set_hits : Prop :=
  ∀ p P r : ℕ, p < P → column_hits p P r 1 = column_slots p P r

/-- In plain words: The window's primes are its primes on the 6n + 1 track plus its primes on the 6n
− 1 track.

**Two tracks.** For a prime `p`, the primes in the window are its 6n+1
primes plus its 6n−1 primes. -/
def window_two_columns : Prop :=
  ∀ p P : ℕ, p.Prime → window_primes p P = column_primes p P 1 + column_primes p P 5

/-- In plain words: For a prime p ≥ 5 and P with no prime strictly between them, the primes on one track
in the window number exactly the track's slots times the product of 1 − 1/q over the wheels q from 5
to p, minus the track error.

**Track Step C identity.** For a prime `p` from 5 on and `P` above it with
no prime strictly between, and `r` = 1 or 5, the primes of track `r` in the
window number exactly the track's main term minus its error. -/
def column_step_c : Prop :=
  ∀ p P r : ℕ, p.Prime → 5 ≤ p → p < P → (∀ q : ℕ, q.Prime → q < P → q ≤ p) →
    (r = 1 ∨ r = 5) →
    (column_primes p P r : ℚ) = column_main p P r - column_error p P r

/-- In plain words: For a prime p ≥ 5 and the next prime P, the window holds at least four primes
exactly when the two track errors together are at most the two track main terms together minus 4.

**Brocard at one base prime, by tracks.** Under the same conditions, the
window holds at least four primes exactly when the two track errors together
are at most the two main terms together minus 4. -/
def brocard_at_iff_columns : Prop :=
  ∀ p P : ℕ, p.Prime → 5 ≤ p → p < P → (∀ q : ℕ, q.Prime → q < P → q ≤ p) →
    (4 ≤ window_primes p P ↔
      column_error p P 1 + column_error p P 5 ≤ column_main p P 1 + column_main p P 5 - 4)

end RNS.BrocardPhases
