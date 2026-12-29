/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# BuchstabIdentity — adding wheels, counted by the first wheel that blocks

Legendre's recurrence for `phi(x, a)`: bringing one more prime wheel into a
set of prime wheels removes exactly the survivors of the earlier wheels among
the multiples of the new prime, and those multiples, divided by the new prime,
are the survivors of the earlier wheels up to the bound divided by the prime.

Buchstab's identity adds several wheels at once: the survivors of the old and
new wheels together are the survivors of the old wheels, minus, for each new
wheel, the positions it is the first new wheel to block. Those are the
multiples of that wheel which no old wheel and no smaller new wheel blocks,
counted as survivors up to the bound divided by that wheel.

The product form is the same bookkeeping for shares: the share escaping every
new wheel is one minus, over each new wheel, its share times the share
escaping the smaller new wheels.

Proof: `RNSSolutions/BuchstabIdentity.lean`. Rests on no other node.
Metadata: `formalization.yaml`.
-/

namespace RNS.BuchstabIdentity

/-- In plain words: Adding one more prime wheel q to a set of wheels removes, from the survivors up
to N, exactly as many numbers as there are survivors of the old wheels up to N divided by q.

**Legendre's recurrence.** For prime wheels `W` and a new prime wheel `q`
not among them, the survivors of `W` and `q` up to `N`, plus the survivors of
`W` up to `N / q`, are the survivors of `W` up to `N`. -/
def legendre_phi_recurrence : Prop :=
  ∀ (W : Finset Nat) (q N : Nat), (∀ r ∈ W, r.Prime) → q.Prime → q ∉ W →
    (survivors_upto (insert q W) N).card + (survivors_upto W (N / q)).card =
      (survivors_upto W N).card

/-- In plain words: The survivors of old and new wheels together are the survivors of the old
wheels, minus, for each new wheel, the positions where it is the first new wheel to block.

**Buchstab's identity.** For prime wheels `W` and further prime wheels `E`
(none of them in `W`), the survivors of all of them up to `N` are the
survivors of `W` up to `N`, minus, for each new wheel `q` in `E`, the
survivors up to `N / q` of `W` together with the new wheels smaller than `q`
(the positions `q` is the first new wheel to block). -/
def buchstab_identity : Prop :=
  ∀ (W E : Finset Nat) (N : Nat), (∀ r ∈ W, r.Prime) → (∀ r ∈ E, r.Prime) → Disjoint W E →
    ((survivors_upto (W ∪ E) N).card : ℤ) =
      ((survivors_upto W N).card : ℤ) -
        ∑ q ∈ E, ((survivors_upto (W ∪ E.filter (fun r => r < q)) (N / q)).card : ℤ)

/-- In plain words: The product of (1 − each share) equals 1 minus the sum, over each share, of that
share times the product of (1 − share) for all the smaller ones.

**The product form.** For any shares `x` of the wheels in `E`, the
product of one minus each share is one minus, over each wheel `q`, its share
times the product of one minus the shares of the wheels smaller than `q`. Stated
for any ordered labels and shares in any commutative ring (Mathlib's
`Finset.prod_one_sub_ordered`); the wheels and real shares are one case. -/
def buchstab_product_identity : Prop :=
  ∀ (ι R : Type) [LinearOrder ι] [CommRing R] (E : Finset ι) (x : ι → R),
    ∏ q ∈ E, (1 - x q) = 1 - ∑ q ∈ E, x q * ∏ r ∈ E.filter (fun r => r < q), (1 - x r)

/-! ## Weights, a fixed factor, and the iterated form

The same identities with each survivor carrying a weight. A survivor `n` of
the wheels from 1 to `N` contributes the weight placed on `d` times `n`, where
`d` is a fixed factor. With every weight 1 and `d = 1` this is the survivor
count of the claims above. The weights take values in any additive group (for
the recurrence, any additive monoid), so counts, signed counts, sums of
logarithms and complex values are all covered.

The iterated form applies Buchstab's identity again to each term it
subtracts, a chosen number of times. After that many rounds the subtracted
positions are sorted by the new wheels that blocked them, largest first.
-/

/-- **The weighted survivor sum.** Each survivor `n` of the wheels `W` from 1
to `N` contributes the weight `w` of `d` times `n`. -/
def weighted_survivors {M : Type} [AddCommMonoid M] (w : Nat → M) (W : Finset Nat)
    (d N : Nat) : M :=
  ∑ n ∈ survivors_upto W N, w (d * n)

/-- In plain words: Give every position a weight and fix a factor d. Adding one more prime wheel q
removes, from the weighted survivors up to N, the weighted survivors of the old wheels up to N
divided by q, now counted with factor d times q.

**Legendre's recurrence, weighted.** For prime wheels `W`, a new prime wheel
`q` not among them, any weights, a factor `d` and a bound `N`: the weighted
survivors of `W` and `q`, plus the weighted survivors of `W` with factor
`d q` up to `N / q`, are the weighted survivors of `W`. -/
def weighted_legendre_recurrence : Prop :=
  ∀ (M : Type) [AddCommMonoid M] (w : Nat → M) (W : Finset Nat) (q d N : Nat),
    (∀ r ∈ W, r.Prime) → q.Prime → q ∉ W →
    weighted_survivors w (insert q W) d N + weighted_survivors w W (d * q) (N / q) =
      weighted_survivors w W d N

/-- In plain words: The weighted survivors equal an alternating sum: for every choice of some of the
wheels, add up the weights on d times the product of the chosen wheels times each m up to N over
that product, with a plus sign for an even number chosen and a minus sign for an odd number.

**Legendre's identity, weighted.** For prime wheels `W`, any weights, a
factor `d` and a bound `N`: the weighted survivors equal the signed sum, over
every choice `S` of some of the wheels, of the weights of `d` times the
product of `S` times `m`, for `m` from 1 to `N` divided by the product of `S`,
with sign `(-1)` to the number chosen. -/
def weighted_legendre : Prop :=
  ∀ (M : Type) [AddCommGroup M] (w : Nat → M) (W : Finset Nat) (d N : Nat),
    (∀ r ∈ W, r.Prime) →
    weighted_survivors w W d N =
      ∑ S ∈ W.powerset, ((-1 : ℤ) ^ S.card) •
        ∑ m ∈ Finset.Icc 1 (N / S.prod id), w (d * S.prod id * m)

/-- In plain words: The weighted survivors of old and new wheels together are the weighted survivors
of the old wheels, minus, for each new wheel q, the weighted survivors up to N over q, with factor d
times q, of the old wheels together with the new wheels below q.

**Buchstab's identity, weighted.** For prime wheels `W`, further prime wheels
`E` (none in `W`), any weights, a factor `d` and a bound `N`: the weighted
survivors of all the wheels are the weighted survivors of `W`, minus, for each
new wheel `q`, the weighted survivors of `W` and the new wheels below `q`,
with factor `d q`, up to `N / q`. -/
def weighted_buchstab : Prop :=
  ∀ (M : Type) [AddCommGroup M] (w : Nat → M) (W E : Finset Nat) (d N : Nat),
    (∀ r ∈ W, r.Prime) → (∀ r ∈ E, r.Prime) → Disjoint W E →
    weighted_survivors w (W ∪ E) d N =
      weighted_survivors w W d N -
        ∑ q ∈ E, weighted_survivors w (W ∪ E.filter (fun r => r < q)) (d * q) (N / q)

/-- In plain words: Apply Buchstab's identity again to every term it subtracts, k times over. The
weighted survivors become an alternating sum over sets of fewer than k new wheels, each set's
product moved into the factor and the bound and only the old wheels sifting, plus an alternating
last sum over sets of exactly k new wheels, where the new wheels below all of the set's members also
sift.

**Buchstab's identity, iterated.** For prime wheels `W`, further prime wheels
`E` (none in `W`), any weights, a factor `d`, a bound `N` and a number of
rounds `k`: the weighted survivors of all the wheels equal the sum, for `j`
below `k`, of `(-1)^j` times the sum over sets `T` of `j` new wheels of the
weighted survivors of `W` with factor `d` times the product of `T` up to `N`
divided by that product; plus `(-1)^k` times the sum over sets `T` of `k` new
wheels of the weighted survivors of `W` and the new wheels below every member
of `T`, with the same factor and bound. -/
def weighted_buchstab_iterate : Prop :=
  ∀ (M : Type) [AddCommGroup M] (w : Nat → M) (W E : Finset Nat) (d N k : Nat),
    (∀ r ∈ W, r.Prime) → (∀ r ∈ E, r.Prime) → Disjoint W E →
    weighted_survivors w (W ∪ E) d N =
      ∑ j ∈ Finset.range k, ((-1 : ℤ) ^ j) •
          ∑ T ∈ E.powersetCard j, weighted_survivors w W (d * T.prod id) (N / T.prod id) +
        ((-1 : ℤ) ^ k) • ∑ T ∈ E.powersetCard k,
          weighted_survivors w (W ∪ E.filter (fun r => ∀ t ∈ T, r < t))
            (d * T.prod id) (N / T.prod id)

end RNS.BuchstabIdentity
