/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# GapConjectures — Legendre, Brocard, Oppermann, Andrica

Four classical conjectures about primes between squares, and the checked
implications among them. Each "survivor bound" says that a window of a certain
length, at one particular place at or just above a square, holds one number
(Legendre's and Oppermann's bounds) or four numbers (the four-survivor bound)
that no small wheel divides; each implies its conjecture. Oppermann's conjecture
in turn implies Andrica's, Legendre's and Brocard's, so Legendre's and
Brocard's each have two independent routes.

**Every conjecture and survivor bound here is open.** They are stated below
and appear only as hypotheses of the claims.

Proof: `RNSSolutions/GapConjectures.lean`; the Brocard step rests on
`TwinSquareWindow` (`open_below_next_square`). Metadata: `formalization.yaml`.

Source of record: `rns_open_conjectures.lean`, Parts 1–5; Brocard from
Oppermann (`brocard_of_oppermann`) is new here, not from the source. The source's
`brocard_blocked` is identical in meaning to `legendre_blocked`, so both
uses are written with the shared Vocabulary definition.
-/

-- Counting "the numbers in a window that no small wheel divides" needs the
-- property to be decidable; `legendre_blocked` is an unbounded existential,
-- so classical decidability is used, exactly as in the source file. The
-- proof file opens it too, so both elaborate the count the same way.
open scoped Classical

namespace RNS.GapConjectures

/-- The survivor bound behind Legendre (open): the run of twice-n consecutive
numbers starting just above n² is not entirely blocked by the primes up to n.
(Stated at that one window only: the form for every window is Jacobsthal's
function of the primorial being at most 2n, which is false, first at n = 43,
and for all large n by Rankin's bound, see `ErdosRankinBound`.) -/
def legendre_window_bound (n : Nat) : Prop :=
  ∃ i, i < 2 * n ∧ ¬ legendre_blocked n (n ^ 2 + 1 + i)

/-- **Legendre's conjecture** (open): a prime lies strictly between every two
consecutive squares from 1 on. -/
def legendre_conjecture : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ p, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The survivor bound behind Brocard (open): the window of length 4p + 4
starting at p² holds at least 4 numbers that no prime up to p divides.
(Stated at that one window only: for large p some window of that length
anywhere on the line is fully blocked, by Rankin's bound.) -/
def four_survivors_bound (p : Nat) : Prop :=
  4 ≤ ((Finset.Ico (p ^ 2) (p ^ 2 + (4 * p + 4))).filter
    (fun y => ¬ legendre_blocked p y)).card

/-- **Brocard's conjecture** (open): between the squares of two consecutive
primes from 3 on there are at least 4 primes. -/
def brocard_conjecture : Prop :=
  ∀ p q, consecutive_primes p q → 3 ≤ p →
    4 ≤ ((Finset.Ico (p ^ 2) (q ^ 2)).filter Nat.Prime).card

/-- The survivor bound behind Oppermann (open), on both sides of n squared:
the run of n − 1 numbers starting just above n² − n has one that no prime up
to n − 1 divides, and the run of n − 1 numbers starting just above n² has one
that no prime up to n divides. (Stated at those two windows only: for every
window it already fails at n = 2.) -/
def oppermann_window_bound (n : Nat) : Prop :=
  (∃ i, i < n - 1 ∧ ¬ legendre_blocked (n - 1) (n ^ 2 - n + 1 + i)) ∧
  (∃ i, i < n - 1 ∧ ¬ legendre_blocked n (n ^ 2 + 1 + i))

/-- **Oppermann's conjecture** (open): for every n from 2 on, a prime lies
strictly between n² − n and n², and another strictly between n² and n² + n. -/
def oppermann_conjecture : Prop :=
  ∀ n : Nat, 2 ≤ n →
    (∃ p, p.Prime ∧ n ^ 2 - n < p ∧ p < n ^ 2) ∧
    (∃ p, p.Prime ∧ n ^ 2 < p ∧ p < n ^ 2 + n)

/-- **Andrica's conjecture** (open), squared twice to stay in whole numbers:
for consecutive primes from 3 on, (gap − 1)² is less than 4 times the smaller
prime — equivalent to the square roots differing by less than 1. -/
def andrica_conjecture : Prop :=
  ∀ p q, consecutive_primes p q → 3 ≤ p → (q - p - 1) ^ 2 < 4 * p

/-- In plain words: If, for every n ≥ 1, the run of 2n numbers just above n² contains one that no prime
up to n divides, then there is always a prime between n² and (n + 1)².

**The survivor bound gives Legendre.** -/
def legendre_of_window_bound : Prop :=
  (∀ n, 1 ≤ n → legendre_window_bound n) → legendre_conjecture

/-- In plain words: If the four-survivor bound holds (at least four numbers in the stretch of length
4p + 4 above p² escape every prime up to p), then at least four primes lie between the squares
of any two consecutive primes from 3 on.

**The four-survivor bound gives Brocard.** -/
def brocard_of_four_survivors : Prop :=
  (∀ p, p.Prime → 3 ≤ p → four_survivors_bound p) → brocard_conjecture

/-- In plain words: If the two-sided survivor bound holds (for every n ≥ 2, the n − 1 numbers just above
n² − n include one that no prime up to n − 1 divides, and the n − 1 numbers just above n² include
one that no prime up to n divides), then for every n ≥ 2 there is a prime between n² − n and n², and
another between n² and n² + n.

**The two-sided survivor bound gives Oppermann.** -/
def oppermann_of_bound : Prop :=
  (∀ n, 2 ≤ n → oppermann_window_bound n) → oppermann_conjecture

/-- In plain words: If Oppermann's conjecture holds, then the square roots of any two consecutive primes
from 3 on differ by less than 1.

**Oppermann gives Andrica.** -/
def andrica_of_oppermann : Prop :=
  oppermann_conjecture → andrica_conjecture

/-- In plain words: If Oppermann's conjecture holds, then so does Legendre's (a prime between each
pair of consecutive squares).

**Oppermann gives Legendre** (a second route to Legendre). -/
def legendre_of_oppermann : Prop :=
  oppermann_conjecture → legendre_conjecture

end RNS.GapConjectures

namespace RNS.GapConjectures

/-- In plain words: If Oppermann's conjecture holds, then at least four primes lie between the
squares of any two consecutive primes from 3 on.

**Oppermann gives Brocard.** Between the squares of two consecutive primes
from 3 on, Oppermann's four intervals (one above the smaller square, two
around the next square, one below the square after) each hold a prime. -/
def brocard_of_oppermann : Prop :=
  oppermann_conjecture → brocard_conjecture

end RNS.GapConjectures
