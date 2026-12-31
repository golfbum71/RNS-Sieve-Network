/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import RNSNetwork.Nodes.TwinIndexForms.Conclusions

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
It restates the conjecture; it does not prove it.

The next prime is the Vocabulary's `consecutive_primes`, "open on every wheel
up to `p`" is `¬ legendre_blocked p n`, and the conjecture is
`TwinIndexForms.twin_prime_conjecture`.

Proof: `RNSSolutions/TwinSquareWindow.lean`, from
`SquareRootShield.square_root_shield`. Metadata: `formalization.yaml`.
-/

namespace RNS.TwinSquareWindow

/-- In plain words: Between a prime and the square of the next prime, any number that no prime up to
the first prime divides is itself prime.

**Open below the next square means prime.** If `p` and `q` are consecutive
primes, a number from 2 up and below `q²` that no prime up to `p` divides is
prime. (Such a number is above `p`: its smallest prime factor is.) -/
def open_below_next_square : Prop :=
  ∀ p q n : Nat, consecutive_primes p q → 2 ≤ n → n < q * q →
    ¬ legendre_blocked p n → n.Prime

/-- For a prime `p`, a pair `n, n + 2` above `p` and below the next prime's square, neither
divisible by any prime up to `p`. -/
def twin_in_window (p : Nat) : Prop :=
  ∃ q n : Nat, consecutive_primes p q ∧ p < n ∧ n + 2 < q * q ∧
    ¬ legendre_blocked p n ∧ ¬ legendre_blocked p (n + 2)

/-- In plain words: There are infinitely many twin primes exactly when, however far out you go, some
prime has a twin pair between itself and the square of the next prime, with neither member
divisible by any prime up to it.

**Twin primes as open pairs in the window.** The twin prime conjecture
(`TwinIndexForms.twin_prime_conjecture`) holds exactly when, beyond every
bound, some prime `p` has an open twin pair between `p` and the next prime's
square. -/
def twin_window_iff : Prop :=
  RNS.TwinIndexForms.twin_prime_conjecture ↔ ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ twin_in_window p

end RNS.TwinSquareWindow
