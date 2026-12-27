/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Data.Finset.Powerset

/-!
# BrunPureSieve — truncated inclusion–exclusion for the wheels

Count the survivors of a set of prime wheels among the positions 1 to `N` by
inclusion–exclusion: start with all positions, take away the multiples of
each wheel, add back the multiples of each pair, and so on. Brun's pure sieve
stops this early. Stopping after the sets of at most an even number of wheels
gives at least the true survivor count; stopping after an odd number gives at
most the true count (the Bonferroni inequalities). Going all the way gives the
count exactly (Legendre's identity).

Brun's pure sieve is where modern sieve theory starts, and the even/odd
alternation is the basic upper- and lower-bound pair behind the fundamental
lemma. Here everything is exact and finite.

Proof: `RNSSolutions/BrunPureSieve.lean`. Rests on no other node.
Metadata: `formalization.yaml`.
-/

namespace RNS.BrunPureSieve

/-- Inclusion–exclusion stopped after the sets of at most `t` wheels: over the
sets `D` of at most `t` wheels, plus or minus (by the parity of the size of
`D`) the number of multiples of the product of `D` among 1 to `N`. -/
def truncated_count (W : Finset Nat) (N t : Nat) : ℤ :=
  ∑ D ∈ W.powerset.filter (fun D => D.card ≤ t), (-1 : ℤ) ^ D.card * ((N / D.prod id : Nat) : ℤ)

/-- In plain words: If you run inclusion-exclusion over the wheels but stop after sets of an even
size, you get at least the true number of survivors.

**Stopping at an even number of wheels overcounts** (Bonferroni). -/
def bonferroni_even : Prop :=
  ∀ (W : Finset Nat) (N t : Nat), (∀ q ∈ W, q.Prime) → Even t →
    ((survivors_upto W N).card : ℤ) ≤ truncated_count W N t

/-- In plain words: If you stop after sets of an odd size, you get at most the true number of
survivors.

**Stopping at an odd number of wheels undercounts** (Bonferroni). -/
def bonferroni_odd : Prop :=
  ∀ (W : Finset Nat) (N t : Nat), (∀ q ∈ W, q.Prime) → Odd t →
    truncated_count W N t ≤ ((survivors_upto W N).card : ℤ)

/-- In plain words: If you keep every set of wheels, inclusion-exclusion gives the number of
survivors exactly (Legendre).

**Going all the way is exact** (Legendre's identity). -/
def legendre_exact : Prop :=
  ∀ (W : Finset Nat) (N t : Nat), (∀ q ∈ W, q.Prime) → W.card ≤ t →
    ((survivors_upto W N).card : ℤ) = truncated_count W N t

/-! ## The same for any function of the position

Brun's sieve for twin primes sifts the products `n (n + 2)`, not the positions
themselves. The truncation inequalities hold for any function of the position:
count the positions `m` from 1 to `N` at which no wheel divides `g m`. -/

/-- The positions from 1 to `N` at which no wheel in `W` divides `g m`. -/
def sifted (W : Finset Nat) (g : Nat → Nat) (N : Nat) : Finset Nat :=
  (Finset.Ioc 0 N).filter (fun m => ∀ q ∈ W, ¬ q ∣ g m)

/-- Inclusion–exclusion for `g`, stopped after the sets of at most `t` wheels:
over the sets `D` of at most `t` wheels, plus or minus the number of positions
from 1 to `N` at which the product of `D` divides `g m`. -/
def truncated_count_fn (W : Finset Nat) (g : Nat → Nat) (N t : Nat) : ℤ :=
  ∑ D ∈ W.powerset.filter (fun D => D.card ≤ t),
    (-1 : ℤ) ^ D.card * (((Finset.Ioc 0 N).filter (fun m => D.prod id ∣ g m)).card : ℤ)

/-- In plain words: For any rule turning a position into a number, stopping inclusion-exclusion at
an even size gives at least the number of positions where no wheel divides that number.

**Stopping at an even number of wheels overcounts, for any `g`.** -/
def bonferroni_even_fn : Prop :=
  ∀ (W : Finset Nat) (g : Nat → Nat) (N t : Nat), (∀ q ∈ W, q.Prime) → Even t →
    ((sifted W g N).card : ℤ) ≤ truncated_count_fn W g N t

/-- In plain words: For any rule turning a position into a number, stopping inclusion-exclusion at an
odd size gives at most the number of positions where no wheel divides that number.

**Stopping at an odd number of wheels undercounts, for any `g`.** -/
def bonferroni_odd_fn : Prop :=
  ∀ (W : Finset Nat) (g : Nat → Nat) (N t : Nat), (∀ q ∈ W, q.Prime) → Odd t →
    truncated_count_fn W g N t ≤ ((sifted W g N).card : ℤ)

/-- In plain words: For the twin pattern (no wheel dividing n × (n + 2)), stopping inclusion-
exclusion at an even size gives an upper bound on the twin survivors (the first stage of Brun's
upper bound).

**Brun's upper bound for the twin pattern.** The positions `n` from 1 to `N`
at which no wheel divides `n (n + 2)` are at most inclusion–exclusion stopped
at an even number of wheels. -/
def twin_bonferroni_upper : Prop :=
  ∀ (W : Finset Nat) (N t : Nat), (∀ q ∈ W, q.Prime) → Even t →
    ((sifted W (fun n => n * (n + 2)) N).card : ℤ) ≤
      truncated_count_fn W (fun n => n * (n + 2)) N t

end RNS.BrunPureSieve
