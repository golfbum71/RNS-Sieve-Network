/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# DenseDivisibility — a cycle built from small wheels splits into two factors of any size

Take a cycle that is the product of distinct wheels, every wheel at most a
bound `y`. For any target `R` from 1 up to the cycle, the cycle has a factor
`d` with `d ≤ R ≤ y * d`: a factor between the target divided by the bound and
the target itself. Polymath called this property *dense divisibility*; it is
why cycles built only from small wheels (smooth widths) get past the
square-root level of distribution in Zhang's method when general widths are
not known to.

The reason is wheel arithmetic: multiply the wheels in one at a time. Each
wheel grows the partial product by at most the bound, so the partial products
climb from 1 to the cycle in steps no larger than a factor `y`, and one of
them lands in every range from `R / y` to `R`. The order of the wheels does
not matter.

`densely_divisible y n` is the property. Claims: `smooth_densely_divisible`
(products of wheels at most `y` have it) and `densely_divisible_factor` (the
splitting: the cycle is a factor in the target range times a cofactor between
the cycle over the target and `y` times that).

Proof: `RNSSolutions/DenseDivisibility.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.DenseDivisibility

/-- **Dense divisibility at bound `y`.** Every target `R` from 1 up to `n` has
a factor `d` of `n` with `d ≤ R ≤ y * d` (a factor between `R / y` and `R`). -/
def densely_divisible (y n : Nat) : Prop :=
  ∀ R : Nat, 1 ≤ R → R ≤ n → ∃ d : Nat, d ∣ n ∧ d ≤ R ∧ R ≤ y * d

/-- In plain words: If you multiply together different primes, each at most some bound you choose,
then for any target from 1 up to the product there is a factor of the product at most the target
but at least the target divided by the bound.

**Smooth cycles are densely divisible.** A product of distinct prime wheels,
each at most the bound `y` (with `y` positive), is densely divisible at `y`. -/
def smooth_densely_divisible : Prop :=
  ∀ (y : Nat), 0 < y → ∀ (s : Finset Nat), (∀ p ∈ s, p.Prime ∧ p ≤ y) →
    densely_divisible y (∏ p ∈ s, p)

/-- In plain words: Such a product of small primes can be split into two factors, one close to any
target you choose (within a factor of the bound) and the other making up the rest.

**Splitting the cycle.** For a product of distinct prime wheels at most `y`
and any target `R` from 1 up to the cycle, the cycle is `d * e` with `d`
between `R / y` and `R`, and the cofactor `e` between the cycle over `R` and
`y` times that. -/
def densely_divisible_factor : Prop :=
  ∀ (y : Nat), 0 < y → ∀ (s : Finset Nat), (∀ p ∈ s, p.Prime ∧ p ≤ y) →
    ∀ R : Nat, 1 ≤ R → R ≤ ∏ p ∈ s, p →
      ∃ d e : Nat, d * e = ∏ p ∈ s, p ∧ d ≤ R ∧ R ≤ y * d ∧
        ∏ p ∈ s, p ≤ R * e ∧ R * e ≤ y * ∏ p ∈ s, p

end RNS.DenseDivisibility
