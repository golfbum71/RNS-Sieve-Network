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
the target itself. This is the single-level case, with whole-number targets,
of what Polymath called *dense divisibility* (their definition allows real
targets and several levels, and is stronger); it is
why cycles built only from small wheels (smooth widths) get past the
square-root level of distribution in Zhang's method when general widths are
not known to.

The reason is wheel arithmetic: multiply the wheels in one at a time. Each
wheel grows the partial product by at most the bound, so the partial products
climb from 1 to the cycle in steps no larger than a factor `y`, and one of
them lands in every range from `R / y` to `R`. The order of the wheels does
not matter.

`densely_divisible y n` is the property. Claims:
`squarefree_smooth_densely_divisible` (products of distinct wheels at most `y`
have it; Polymath's Lemma 2.10 covers every `y`-smooth number, repeats
allowed) and `densely_divisible_factor` (the splitting, for any densely
divisible number: it is a factor in the target range times a cofactor between
the number over the target and `y` times that).

Proof: `RNSSolutions/DenseDivisibility.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.DenseDivisibility

/-- **Dense divisibility at bound `y`, single level, whole-number targets.** Every target `R`
from 1 up to `n` has a factor `d` of `n` with `d ≤ R ≤ y * d` (a factor between `R / y` and `R`).
Polymath's dense divisibility allows real targets and is stronger. -/
def densely_divisible (y n : Nat) : Prop :=
  ∀ R : Nat, 1 ≤ R → R ≤ n → ∃ d : Nat, d ∣ n ∧ d ≤ R ∧ R ≤ y * d

/-- In plain words: If you multiply together different primes, each at most some bound you choose,
then for any target from 1 up to the product there is a factor of the product at most the target
but at least the target divided by the bound.

**Smooth cycles are densely divisible.** A product of distinct prime wheels,
each at most the bound `y` (with `y` positive), is densely divisible at `y`.
This is the squarefree case; Polymath's Lemma 2.10 covers every `y`-smooth
number. -/
def squarefree_smooth_densely_divisible : Prop :=
  ∀ (y : Nat), 0 < y → ∀ (s : Finset Nat), (∀ p ∈ s, p.Prime ∧ p ≤ y) →
    densely_divisible y (∏ p ∈ s, p)

/-- In plain words: A densely divisible number (such as a product of small primes) can be split into
two factors, one close to any target you choose (within a factor of the bound) and the other making
up the rest.

**Splitting.** For a number `n` densely divisible at `y` and any target `R`
from 1 up to `n`, `n` is `d * e` with `d` between `R / y` and `R`, and the
cofactor `e` between `n` over `R` and `y` times that. With
`squarefree_smooth_densely_divisible` this splits every cycle of prime wheels
at most `y`. -/
def densely_divisible_factor : Prop :=
  ∀ (y n : Nat), densely_divisible y n → ∀ R : Nat, 1 ≤ R → R ≤ n →
    ∃ d e : Nat, d * e = n ∧ d ≤ R ∧ R ≤ y * d ∧ n ≤ R * e ∧ R * e ≤ y * n

end RNS.DenseDivisibility
