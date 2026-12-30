/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# TraversalOrder — the order a single rotating wheel visits the survivors

With every wheel frozen but one, the surviving positions of the combined
cycle are evenly spaced, `step` apart, where `step` is the product of the
frozen wheels (`UniformSubdivision` counts this set). This node is about the
*order* the rotating wheel visits them in.

Number the survivors by size, rung `j` at `base + j * step`. Reading the
rotating wheel `p` at rung `j` gives `(base + j * step) % p`. As the rung
index climbs by one, that reading advances by the fixed amount `step % p`
(`traversal_stride`); the rungs themselves climb by a fixed `step` in size
(`traversal_monotone`), so one fixed backward rotation walks the survivors
from the largest down to the smallest. When `step` shares no factor with the
rotating wheel (it is a product of other wheels, so it never does), one full
turn lands on every reading exactly once (`traversal_covers`): the visit is a
single closed cycle (the star polygon with the stride as its step); the
inverse of the stride is the number of rungs it takes to move the reading
forward one notch (`traversal_stride_invertible`). `traversal_covers` is stated on wheel
positions (the remainder of the rung number).

The node named `Sawtooth` in this network is a different object — Legendre's
survivor-count-minus-share. This is the visiting-order sawtooth. The
three-gap structure of the run lengths is not formalized here.

Proof: `RNSSolutions/TraversalOrder.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.TraversalOrder

/-- In plain words: Reading a rotating wheel at evenly spaced rungs, each step up the ladder moves
the reading on the wheel forward by the same fixed amount (the spacing's remainder on that
wheel).

**Stride.** Reading the rotating wheel `p` at the survivor rungs
`base + j * step`, one rung up advances the reading by the fixed amount
`step % p`. -/
def traversal_stride : Prop :=
  ∀ (p base step j : Nat),
    (base + (j + 1) * step) % p = ((base + j * step) % p + step % p) % p

/-- In plain words: With a positive spacing, each rung is bigger than the one before by exactly the
spacing, so climbing the ladder means going up in size.

**Monotone rungs.** With a positive spacing, the survivor rungs climb by a
fixed `step` in size as the rung index climbs, so rung order is size order and
walking the index downward decreases the value. -/
def traversal_monotone : Prop :=
  ∀ (base step j : Nat), 0 < step →
    base + j * step < base + (j + 1) * step ∧
      (base + (j + 1) * step) - (base + j * step) = step

/-- In plain words: On a prime wheel, if the spacing is not a multiple of the wheel, one full turn
of the ladder lands on every position of the wheel exactly once.

**Covers.** When the spacing shares no factor with the rotating wheel, one
full turn lands on every reading exactly once: the reading map on the wheel's
cycle is a bijection. -/
def traversal_covers : Prop :=
  ∀ (p : Nat), p.Prime → ∀ (base step : ZMod p), step ≠ 0 →
    Function.Bijective (fun j : ZMod p => base + step * j)

/-- In plain words: On a prime wheel, a spacing that is not a multiple of the wheel can be undone: some
number of steps lands exactly one position further on (the number of rungs it takes to move the
reading forward one notch).

**Inverse of the stride.** The stride has a multiplicative inverse on the
wheel: the number of rungs it takes to move the reading forward one notch. -/
def traversal_stride_invertible : Prop :=
  ∀ (p : Nat), p.Prime → ∀ (step : ZMod p), step ≠ 0 →
    ∃ y : ZMod p, step * y = 1

end RNS.TraversalOrder
