/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Data.Rat.Defs

/-!
# DiscrepancyBound — how far the survivor count strays from its share

For prime wheels `W`, the survivors up to a point and their proportional share
(the point times the share of survivors in one cycle) drift apart and back.
Between two whole numbers the discrepancy only falls, at the share's rate, and at a
survivor it jumps up by one. So the discrepancy is bounded by `D` at every real point
exactly when it is at most `D` at every whole number (the top of each jump) and
at least `-D` just before the next whole number (the bottom of each fall):
`discrepancy_bound W D` says this.

`discrepancy_bound_insert` (Codecà and Nair 1998, Theorem 1(i)): adding one new
prime wheel `p` at most doubles the bound, minus one over the new prime. If the
old wheels' discrepancy never exceeds `D`, the new wheels' discrepancy never exceeds
`2 * D - 1 / p`.

The proof uses Meissel's identity (`BuchstabIdentity.legendre_phi_recurrence`): the
new discrepancy at a point is the old discrepancy there minus the old
discrepancy at the point divided by `p`. Going the other way from the point (to the first survivor above the
point divided by `p`, or the last one below it) gives two bounds, and one of
them always reaches `2 * D - 1 / p`.

Proof: `RNSSolutions/DiscrepancyBound.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.DiscrepancyBound

open RNS

/-- The share of survivors in one full cycle of the wheels `W`. -/
def share (W : Finset Nat) : ℚ :=
  ((survivors_upto W (W.prod id)).card : ℚ) / ((W.prod id : ℕ) : ℚ)

/-- **The discrepancy between the survivor count and its share stays within `D`.** At
every whole number `n` the survivors up to `n` exceed their share by at most
`D` (the top of a jump), and just before `n + 1` they fall short of it by at
most `D` (the bottom of the fall). This is the same as the discrepancy staying within
`D` at every real point from 0 on. -/
def discrepancy_bound (W : Finset Nat) (D : ℚ) : Prop :=
  ∀ n : Nat,
    ((survivors_upto W n).card : ℚ) - (n : ℚ) * share W ≤ D ∧
      -D ≤ ((survivors_upto W n).card : ℚ) - ((n : ℚ) + 1) * share W

/-- In plain words: If, for some set of prime wheels, the survivor count up to every point stays
within D of its proportional share, then after adding one more prime wheel p it stays within 2D
− 1/p.

**Adding one wheel at most doubles the largest discrepancy, minus one over the new
prime.** For prime wheels `W` and a new prime `p`, if the discrepancy for `W` stays
within `D`, the discrepancy for `W` with `p` added stays within `2 * D - 1 / p`. -/
def discrepancy_bound_insert : Prop :=
  ∀ (W : Finset Nat) (p : Nat) (D : ℚ), p.Prime → (∀ q ∈ W, q.Prime) → p ∉ W →
    discrepancy_bound W D → discrepancy_bound (insert p W) (2 * D - 1 / (p : ℚ))

end RNS.DiscrepancyBound
