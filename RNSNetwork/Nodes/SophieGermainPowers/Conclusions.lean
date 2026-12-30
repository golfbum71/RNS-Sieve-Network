/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# SophieGermainPowers — on the wheel of size 2p+1, p-th powers have three positions

Let `p` be a Sophie Germain prime, so `2p + 1` is prime too, and take the
wheel of size `2p + 1`. Raising any number to the `p`-th power lands it on
only three of the wheel's positions: 0 (when the wheel blocks the number),
1, or the last position (one less than the wheel size, written -1). The
reason is Fermat's little theorem: a number the wheel does not block, raised
to the power `2p`, is back at position 1, so its `p`-th power squares to 1.

This is the wheel fact behind Sophie Germain's theorem: it makes the wheel
of size `2p + 1` an auxiliary prime for `p` (node `GermainAuxiliary`,
`sophie_germain_wheel_auxiliary`), and Germain's general theorem does the
rest (node `SophieGermainTheorem`). The consequence that the wheel blocks
one of three numbers whose `p`-th powers it blocks the sum of is
`GermainAuxiliary.three_powers_blocked`.

Proof: `RNSSolutions/SophieGermainPowers.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.SophieGermainPowers

/-- In plain words: When 2p + 1 is prime, any integer raised to the p-th power lands on just three
positions of the wheel of size 2p + 1: 0, 1 or −1. (In the network p is a Sophie Germain prime;
the wheel's primality is all the count needs.)

**Three positions for p-th powers.** For a whole number `p` with `2p + 1`
prime, every integer's `p`-th power sits at position 0, 1 or -1 on the wheel of
size `2p + 1`. -/
def pth_power_positions : Prop :=
  ∀ p : Nat, (2 * p + 1).Prime → ∀ t : Int,
    ((t ^ p : Int) : ZMod (2 * p + 1)) = 0 ∨ ((t ^ p : Int) : ZMod (2 * p + 1)) = 1 ∨
      ((t ^ p : Int) : ZMod (2 * p + 1)) = -1

end RNS.SophieGermainPowers
