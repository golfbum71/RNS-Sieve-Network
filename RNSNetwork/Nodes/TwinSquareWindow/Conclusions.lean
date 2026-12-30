/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# TwinSquareWindow — twin primes as open pairs below the next prime's square

Freeze the wheels up to a prime `p` and let `q` be the next prime. Between `p`
and `q²` a composite number always carries one of the frozen wheels: a number there
that no frozen wheel blocks is prime (`open_below_next_square`, from the
square-root shield). So the twin prime conjecture says exactly that, for
infinitely many `p`, some pair `n, n + 2` lies in that stretch with both
numbers open on every wheel up to `p` (`twin_window_iff`). Each twin pair picks
its own `p`: the largest prime whose square is at most the pair's top.

An elementary consequence of the square-root test for primality (the sieve of
Eratosthenes); no published source for the equivalence in this form was found.
The wheel wording was introduced by Claude in a discussion with Geoffrey
Fischer on 2026-12-09. It restates the conjecture; it does not prove it.

Proof: `RNSSolutions/TwinSquareWindow.lean`, from
`SquareRootShield.square_root_shield`. Metadata: `formalization.yaml`.
-/

namespace RNS.TwinSquareWindow

/-- `q` is the next prime after `p`: prime, above `p`, with no prime between. -/
def next_prime_after (p q : Nat) : Prop :=
  q.Prime ∧ p < q ∧ ∀ r : Nat, p < r → r < q → ¬ r.Prime

/-- `n` is open on every wheel up to `p`: no prime up to `p` divides it. -/
def open_upto (p n : Nat) : Prop :=
  ∀ w : Nat, w.Prime → w ≤ p → ¬ w ∣ n

/-- In plain words: Between a prime and the square of the next prime, any number that no prime up to
the first prime divides is itself prime.

**Open below the next square means prime.** If `q` is the next prime after
`p`, a number from 2 up, above `p` and below `q²`, open on every wheel up to
`p`, is prime. -/
def open_below_next_square : Prop :=
  ∀ p q n : Nat, next_prime_after p q → 2 ≤ n → p < n → n < q * q →
    open_upto p n → n.Prime

/-- A pair `n, n + 2` above `p` and below the next prime's square, both open on
every wheel up to `p`. -/
def twin_in_window (p : Nat) : Prop :=
  ∃ q n : Nat, next_prime_after p q ∧ p < n ∧ n + 2 < q * q ∧
    open_upto p n ∧ open_upto p (n + 2)

/-- The twin prime conjecture: twin pairs beyond every bound. Stated, never
claimed. -/
def twin_prime_conjecture : Prop :=
  ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ t.Prime ∧ (t + 2).Prime

/-- In plain words: There are infinitely many twin primes exactly when, however far out you go, some
prime has a twin pair between itself and the square of the next prime, with neither member
divisible by any prime up to it.

**Twin primes as open pairs in the window.** The twin prime conjecture
holds exactly when, beyond every bound, some prime `p` has an open twin pair
between `p` and the next prime's square. -/
def twin_window_iff : Prop :=
  twin_prime_conjecture ↔ ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ p.Prime ∧ twin_in_window p

end RNS.TwinSquareWindow
