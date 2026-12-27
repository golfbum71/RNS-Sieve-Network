/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# ErdosRankin — blocking a long run with one position per wheel (stage 1: the wheel part)

The Westzynthius–Erdős–Rankin construction of long blocked runs (Ford,
Section 8.2.1). Take the wheels up to `x` and the stretch of numbers from
`x + 1` to `y`. Choose the blocked position of each wheel in three groups:

* **position 0** on the tiny wheels (up to `w`) and on the upper-middle wheels
  (from just above `z` up to a quarter of `x`). A number of the stretch that
  survives these has no small factor and no factor in that band, so it is
  either a prime or built only from the wheels between `w` and `z`
  (`survivor_structure`), as long as `4y` is below `(x + 1)(w + 1)`;
* **the busiest position** on each wheel between `w` and `z`: some position of
  a wheel `p` holds at least one `p`-th of any set of numbers
  (`best_position`), so choosing it wheel by wheel leaves at most the set's
  size times the product of one minus one over each wheel
  (`greedy_sieve`), here applied to the primes of the stretch;
* **one leftover each** on the large wheels (above a quarter of `x`): any set
  of leftovers no bigger than the number of such wheels can be covered, one
  leftover per wheel (`cover_leftovers`).

Together (`erdos_rankin_cover`): if the primes of the stretch times that
product, plus the numbers of the stretch built only from the wheels between
`w` and `z`, are at most the number of primes above a quarter of `x` up to
`x`, then some setting of the wheels up to `x` blocks the whole stretch from
`x + 1` to `y`. All of this is finite counting on the wheel.

Stage 2 (`ErdosRankinBound`, built) supplies the counts: the prime number theorem and Mertens'
product for the two prime counts and the product, and a strong count of the
numbers built from mid-sized wheels. With `y` about `x log x log log log x /
(log log x)²` that gives Rankin's bound for the longest blocked run.

Proof: `RNSSolutions/ErdosRankin.lean`. Rests on no other node; the stretch
is stated as a blocked run in `BlockingRuns`' form. Metadata:
`formalization.yaml`.
-/

namespace RNS.ErdosRankin

/-- The number `n` lands on the blocked position `a p` of some wheel `p` of `W`. -/
abbrev covers (W : Finset ℕ) (a : ℕ → ℕ) (n : ℕ) : Prop := ∃ p ∈ W, n % p = a p % p

/-- The primes above `lo` up to `hi`. -/
def primes_in (lo hi : ℕ) : Finset ℕ := (Finset.Ioc lo hi).filter Nat.Prime

/-- The numbers above `lo` up to `hi` whose prime factors all lie above `w` and at most `z`. -/
def mid_smooth (w z lo hi : ℕ) : Finset ℕ :=
  (Finset.Ioc lo hi).filter (fun n => ∀ p ∈ n.primeFactors, w < p ∧ p ≤ z)

/-- In plain words: On any wheel, some position holds at least its share (one over the wheel size)
of any finite set of numbers.

**The busiest position.** -/
def best_position : Prop :=
  ∀ (A : Finset ℕ) (p : ℕ), 0 < p →
    ∃ r < p, (A.card : ℝ) ≤ p * ((A.filter (fun n => n % p = r)).card : ℝ)

/-- In plain words: Choosing the busiest position on each wheel in turn leaves at most the set's
size times the product over the wheels of (1 − 1/wheel) uncovered.

**Greedy blocking.** -/
def greedy_sieve : Prop :=
  ∀ (S A : Finset ℕ), (∀ p ∈ S, 0 < p) → ∃ a : ℕ → ℕ,
    ((A.filter (fun n => ¬ covers S a n)).card : ℝ) ≤ A.card * ∏ p ∈ S, (1 - 1 / (p : ℝ))

/-- In plain words: A positive number with no prime factor up to w and none from just above z to a
quarter of x, and with 4n below (x + 1)(w + 1), is either a prime or built only from primes above w
and at most z.

**What survives the zero positions.** -/
def survivor_structure : Prop :=
  ∀ (w z x n : ℕ), 0 < n → (∀ p, p.Prime → p ∣ n → w < p ∧ (p ≤ z ∨ x < 4 * p)) →
    4 * n < (x + 1) * (w + 1) → n.Prime ∨ ∀ p, p.Prime → p ∣ n → w < p ∧ p ≤ z

/-- In plain words: Any set of leftover numbers no bigger than a set of wheels can be covered, each
leftover by the blocked position of its own wheel.

**One leftover per wheel.** -/
def cover_leftovers : Prop :=
  ∀ (U P : Finset ℕ), U.card ≤ P.card → ∃ a : ℕ → ℕ, ∀ u ∈ U, covers P a u

/-- In plain words: If the primes from x + 1 to y, times the product over the wheels above w up to z
of (1 − 1/wheel), plus the numbers from x + 1 to y built only from those wheels, are at most the
number of primes above a quarter of x up to x, then some choice of one blocked position per wheel
up to x blocks every number from x + 1 to y (given w < z, 4z ≤ x and 4y < (x + 1)(w + 1)).

**The Erdős–Rankin covering, given the counts.** -/
def erdos_rankin_cover : Prop :=
  ∀ (w z x y : ℕ), w < z → 4 * z ≤ x → 4 * y < (x + 1) * (w + 1) →
    ((primes_in x y).card : ℝ) * ∏ p ∈ primes_in w z, (1 - 1 / (p : ℝ))
        + (mid_smooth w z x y).card ≤ (primes_in (x / 4) x).card →
    ∃ b : ∀ q : active_primes (x + 1), ZMod (q : ℕ), ∀ i < y - x,
      ∃ q : active_primes (x + 1), ((x + 1 + i : ℕ) : ZMod (q : ℕ)) = b q

end RNS.ErdosRankin
