/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic

/-!
# BrunTwinCount — counting the twin multiples of a set of wheels, up to an error of `twin_rho`

`BrunPureSieve` bounds the twin survivors by
inclusion–exclusion over sets of wheels; each term counts the positions `m`
from 1 to `N` where the product of a set of wheels divides `m` times `m + 2`.
This node counts those positions, to within the number of twin roots; the
count is used in `BrunTwinBound`.

Take a set of distinct prime wheels and their product. In one full cycle of
the product, the positions where the product divides `m` times `m + 2` number
one for the wheel at 2 and two for every odd wheel, multiplied together
(`twin_rho`). The cycle repeats, so up to `N` the count is `N` times that
number divided by the product, off by at most that number. The same holds
for `m (m + c)` at any shift `c` (`shift_multiples_count`): one root for a
wheel dividing `c`, two otherwise. Used by `SelbergTwinRails` for prime pairs
at any gap and Goldbach pairs.

Both counts are `PatternUpperBound.pattern_multiples_count` for the forms `m`
and `m + c`; the twin count is the shift 2.

Proof: `RNSSolutions/BrunTwinCount.lean`. Rests on `PatternUpperBound`.
Metadata: `formalization.yaml`.
-/

namespace RNS.BrunTwinCount

/-- The number of twin roots in one cycle of the product of `D`: one for the
wheel at 2, two for every other wheel, multiplied together. -/
def twin_rho (D : Finset Nat) : Nat := ∏ p ∈ D, (if p = 2 then 1 else 2)

/-- In plain words: For a product of different prime wheels, the positions m up to N where the
product divides m × (m + 2) number N times (the number of twin roots) divided by the product,
off by at most the number of twin roots.

**The twin multiples count.** For a set of distinct prime wheels with
product `d`, the positions `m` from 1 to `N` where `d` divides `m (m + 2)`
number `N · twin_rho / d`, off by at most `twin_rho`. -/
def twin_multiples_count : Prop :=
  ∀ (D : Finset Nat) (N : Nat), (∀ p ∈ D, p.Prime) →
    |((((Finset.Ioc 0 N).filter (fun m => D.prod id ∣ m * (m + 2))).card : ℕ) : ℝ)
        - (N : ℝ) * ((twin_rho D : ℕ) : ℝ) / ((D.prod id : ℕ) : ℝ)|
      ≤ ((twin_rho D : ℕ) : ℝ)

/-- The number of roots of `x (x + c)` in one cycle of the product of `D`: one
for a wheel dividing `c`, two for every other wheel, multiplied together. -/
def shift_rho (c : Nat) (D : Finset Nat) : Nat := ∏ p ∈ D, (if p ∣ c then 1 else 2)

/-- In plain words: The same for m × (m + c) with any shift c: the count is N times (the number of
roots) over the product, off by at most the number of roots (one root for a wheel dividing c,
two otherwise).

**The multiples count at any shift.** For a set of distinct prime wheels
with product `d` and any shift `c`, the positions `m` from 1 to `N` where `d`
divides `m (m + c)` number `N · shift_rho / d`, off by at most `shift_rho`. -/
def shift_multiples_count : Prop :=
  ∀ (D : Finset Nat) (c N : Nat), (∀ p ∈ D, p.Prime) →
    |((((Finset.Ioc 0 N).filter (fun m => D.prod id ∣ m * (m + c))).card : ℕ) : ℝ)
        - (N : ℝ) * ((shift_rho c D : ℕ) : ℝ) / ((D.prod id : ℕ) : ℝ)|
      ≤ ((shift_rho c D : ℕ) : ℝ)

end RNS.BrunTwinCount
