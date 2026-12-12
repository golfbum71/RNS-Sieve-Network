/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.NumberTheory.Fermat
import RNSNetwork.Vocabulary

/-!
# FermatMersenneWheels — Fermat and Mersenne numbers on the wheels

Where the Fermat numbers `2^(2^j) + 1` and the Mersenne numbers `2^p - 1` sit
in the 6n±1 framework, and which wheels can block them.

* Columns and indices. From `j = 1` on, every Fermat number is in the 6n - 1
  column (`fermat_column`), and its index `n` steps to `6n² - 4n + 1` at the
  next Fermat number (`fermat_index_step`). For every odd exponent the Mersenne
  number is in the 6n + 1 column (`mersenne_column`), and raising the exponent
  by 2 steps the index `n` to `4n + 1` (`mersenne_index_step`).
* One chance per wheel. A wheel blocks at most one Fermat number
  (`fermat_one_wheel`, Goldbach's coprimality), and at most one Mersenne
  number with a prime exponent (`mersenne_one_wheel`).
* Which wheels can block. A wheel blocking the Fermat number with `j ≥ 2` has
  the form `k · 2^(j+2) + 1` (`fermat_wheel_form`, Euler and Lucas); a wheel
  blocking `2^p - 1`, `p` an odd prime, leaves 1 on division by `2p`
  (`mersenne_wheel_form`, Fermat); and if `p` leaves 3 on division by 4 and
  `2p + 1` is prime, wheel `2p + 1` always blocks `2^p - 1`
  (`euler_lagrange_block`, stated by Euler 1750, proved by Lagrange 1775).

The wheel facts are classical; the column and index steps and reading them as
positions in the 6n±1 framework are this network's.

Proof: `RNSSolutions/FermatMersenneWheels.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.FermatMersenneWheels

/-- In plain words: Every Fermat number from the second one on (5, 17, 257, ...) sits one below a
multiple of 6.

**Fermat column.** From `j = 1` on, the Fermat number leaves 5 on division
by 6 (it sits at 6n - 1). -/
def fermat_column : Prop :=
  ∀ j : Nat, 1 ≤ j → Nat.fermatNumber j % 6 = 5

/-- In plain words: If one Fermat number sits at position n of the 6n − 1 column, the next Fermat
number sits at position 6n² − 4n + 1.

**Fermat index step.** If `2^(2^j) + 1 = 6n - 1`, then
`2^(2^(j+1)) + 1 = 6(6n² - 4n + 1) - 1`. -/
def fermat_index_step : Prop :=
  ∀ (j : Nat) (n : Int), (2 : Int) ^ (2 ^ j) + 2 = 6 * n →
    (2 : Int) ^ (2 ^ (j + 1)) + 2 = 6 * (6 * n ^ 2 - 4 * n + 1)

/-- In plain words: Two to any odd power, minus 1, sits one above a multiple of 6.

**Mersenne column.** For every odd exponent `2k + 1`, `2^(2k+1) - 1` leaves
1 on division by 6 (it sits at 6n + 1). -/
def mersenne_column : Prop :=
  ∀ k : Nat, (2 ^ (2 * k + 1) - 1) % 6 = 1

/-- In plain words: If 2^(2k+1) − 1 sits at position n of the 6n + 1 column, then 2^(2k+3) − 1 sits
at position 4n + 1.

**Mersenne index step.** If `2^(2k+1) - 1 = 6n + 1`, then
`2^(2k+3) - 1 = 6(4n + 1) + 1`. -/
def mersenne_index_step : Prop :=
  ∀ k n : Nat, 2 ^ (2 * k + 1) = 6 * n + 2 → 2 ^ (2 * k + 3) = 6 * (4 * n + 1) + 2

/-- In plain words: A prime wheel can divide at most one Fermat number, because different Fermat
numbers share no factor (Goldbach).

**One Fermat number per wheel.** A prime dividing two Fermat numbers
divides the same one twice: they are the same Fermat number. -/
def fermat_one_wheel : Prop :=
  ∀ q : Nat, q.Prime → ∀ i j : Nat,
    q ∣ Nat.fermatNumber i → q ∣ Nat.fermatNumber j → i = j

/-- In plain words: A prime wheel can divide at most one Mersenne number 2^p − 1 with p prime.

**One Mersenne number per wheel.** A prime dividing `2^p - 1` and
`2^p' - 1` for primes `p, p'` forces `p = p'`. -/
def mersenne_one_wheel : Prop :=
  ∀ q : Nat, q.Prime → ∀ p p' : Nat, p.Prime → p'.Prime →
    q ∣ 2 ^ p - 1 → q ∣ 2 ^ p' - 1 → p = p'

/-- In plain words: Any prime dividing the j-th Fermat number (j at least 2) is one more than a
multiple of 2^(j+2) (Euler, sharpened by Lucas).

**Fermat wheel form** (Euler, sharpened by Lucas). A prime dividing the
Fermat number with `j ≥ 2` is `k · 2^(j+2) + 1` for some `k`. -/
def fermat_wheel_form : Prop :=
  ∀ j q : Nat, 1 < j → q.Prime → q ∣ Nat.fermatNumber j →
    ∃ k, q = k * 2 ^ (j + 2) + 1

/-- In plain words: For an odd prime p, any prime dividing 2^p − 1 is one more than a multiple of 2p
(Fermat).

**Mersenne wheel form** (Fermat). For an odd prime `p`, a prime dividing
`2^p - 1` leaves 1 on division by `2p`. -/
def mersenne_wheel_form : Prop :=
  ∀ p q : Nat, p.Prime → p ≠ 2 → q.Prime → q ∣ 2 ^ p - 1 → q % (2 * p) = 1

/-- In plain words: If p is a prime one below a multiple of 4 and 2p + 1 is also prime, then 2p + 1
divides 2^p − 1 (Euler 1750, Lagrange 1775).

**Euler–Lagrange block.** If the prime `p` leaves 3 on division by 4 and
`2p + 1` is prime, then `2p + 1` divides `2^p - 1`. -/
def euler_lagrange_block : Prop :=
  ∀ p : Nat, p.Prime → p % 4 = 3 → (2 * p + 1).Prime → (2 * p + 1) ∣ 2 ^ p - 1

end RNS.FermatMersenneWheels
