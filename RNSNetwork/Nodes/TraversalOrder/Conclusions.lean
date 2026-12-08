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
single closed cycle, the star polygon `{p / y}`, whose winding number `y` is
the inverse of the stride (`traversal_winding`).

The node named `Sawtooth` in this network is a different object — Legendre's
survivor-count-minus-share. This is the visiting-order sawtooth. The
three-gap structure of the run lengths is not formalized here.

Proof: `RNSSolutions/TraversalOrder.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.TraversalOrder

/-- **Stride.** Reading the rotating wheel `p` at the survivor rungs
`base + j * step`, one rung up advances the reading by the fixed amount
`step % p`. -/
def traversal_stride : Prop :=
  ∀ (p base step j : Nat),
    (base + (j + 1) * step) % p = ((base + j * step) % p + step % p) % p

/-- **Monotone rungs.** With a positive spacing, the survivor rungs climb by a
fixed `step` in size as the rung index climbs, so rung order is size order and
walking the index downward decreases the value. -/
def traversal_monotone : Prop :=
  ∀ (base step j : Nat), 0 < step →
    base + j * step < base + (j + 1) * step ∧
      (base + (j + 1) * step) - (base + j * step) = step

/-- **Covers.** When the spacing shares no factor with the rotating wheel, one
full turn lands on every reading exactly once: the reading map on the wheel's
cycle is a bijection. -/
def traversal_covers : Prop :=
  ∀ (p : Nat) [Fact p.Prime] (base step : ZMod p), step ≠ 0 →
    Function.Bijective (fun j : ZMod p => base + step * j)

/-- **Winding number.** The stride has a multiplicative inverse on the wheel:
the number of rungs one notch of the wheel jumps — the winding number `y` of
the star polygon `{p / y}`. -/
def traversal_winding : Prop :=
  ∀ (p : Nat) [Fact p.Prime] (step : ZMod p), step ≠ 0 →
    ∃ y : ZMod p, step * y = 1

end RNS.TraversalOrder
