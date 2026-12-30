/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# SophieGermainTheorem — the first case of Fermat's Last Theorem for Sophie Germain primes

Sophie Germain's theorem (about 1823). Let `p` be a prime with `2p + 1` also
prime. If `x^p + y^p + z^p = 0` in integers, then `p` divides `x y z`. For
odd `p` this is the "first case" of Fermat's Last Theorem for the exponent
`p`: `x^p + y^p = z^p` has no solution with `p` dividing none of `x, y, z`.

Where the RNS enters: everything rests on the wheel of size `2p + 1`, on
which `p`-th powers sit at only three positions (node `SophieGermainPowers`).
That makes the wheel auxiliary for `p` (node `GermainAuxiliary`): no two
nonzero `p`-th powers are neighbours, and `p` itself is not a `p`-th power.
Germain's general theorem for an auxiliary wheel then gives the result for
odd `p`; `p = 2` is a sum of three squares. This is the classical theorem in
its traditional form, kept as its own node.

Proof: `RNSSolutions/SophieGermainTheorem.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.SophieGermainTheorem

/-- In plain words: If p and 2p + 1 are both prime and three integers (positive, negative or zero)
satisfy x^p + y^p + z^p = 0, then p divides one of them.

**Sophie Germain's theorem.** For a prime `p` with `2p + 1` prime, any
integer solution of `x^p + y^p + z^p = 0` has `p` dividing `x y z`. -/
def sophie_germain_theorem : Prop :=
  ∀ p : Nat, p.Prime → (2 * p + 1).Prime → ∀ x y z : Int,
    x ^ p + y ^ p + z ^ p = 0 → (p : Int) ∣ x * y * z

/-- In plain words: If p is an odd prime and 2p + 1 is also prime, then any integer solution of x^p +
y^p = z^p has p dividing one of x, y, z (the first case of Fermat's Last Theorem for Sophie Germain
primes).

**Fermat's Last Theorem, first case, for Sophie Germain primes.** For an
odd prime `p` with `2p + 1` prime, any integer solution of `x^p + y^p = z^p`
has `p` dividing `x y z`. -/
def fermat_first_case : Prop :=
  ∀ p : Nat, p.Prime → p ≠ 2 → (2 * p + 1).Prime → ∀ x y z : Int,
    x ^ p + y ^ p = z ^ p → (p : Int) ∣ x * y * z

end RNS.SophieGermainTheorem
