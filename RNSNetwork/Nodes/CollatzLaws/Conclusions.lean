/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.CollatzHub.Conclusions
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# CollatzLaws — exact laws from the Collatz notes, sections 42 to 49

Exact results from `docs/COLLATZ_NOTES.md`, stated with `CollatzHub`'s
one-digit step `syr` (halve an even number, send an odd `x` to `(3x + 1)/2`) and its
odd-step count `tOdd`:

* `same_quotient` (section 42): after any number `k` of steps, the number reached,
  divided by 3 to the number of odd steps and rounded down, equals the start divided
  by `2^k` and rounded down. In particular the start is below `2^k` exactly when the
  number reached is below `3^(odd steps)`.
* `pioneer_peaks` (section 44): two pioneers (each the smallest number whose path
  tops out at its peak) whose climbs to their peaks share a value are the same
  number. So pioneer climbs never share a value.
* `run_periodic` (section 49): after the top `3^d · m − 1` of a run, the first `j + 3`
  steps take the same odd/even pattern when `d` grows by `2^(j+1)`, because
  `3^(2^(j+1))` leaves remainder 1 on division by `2^(j+3)` (`three_pow_period`).
* `ternary_zeros_two_pow` (added 2026-12-27): the mirror of `three_pow_period`, powers
  of 2 against powers of 3. For even `e`, the number of base-3 zeros at the end of
  `2^e + 2` is one more than at the end of `e − 1`. Lemma 1 of the all-even note in
  KokunoYumeto's collatz-workbench, where it puts each family of shared-future pairs
  on its base-3 layer.

Proofs: `RNSSolutions/CollatzLaws.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.CollatzLaws

open RNS.CollatzHub

/-- In plain words: After any number of halving-style Collatz steps, the number you reach divided by
3 to the number of odd steps (rounded down) equals the starting number divided by 2 to the
number of steps (rounded down).

**The same-quotient law** (notes section 42). For every start `x` and every number
of steps `k`, with `u` the odd steps among them:
`⌊syr^[k] x / 3^u⌋ = ⌊x / 2^k⌋`. -/
def same_quotient : Prop :=
  ∀ x k : Nat, syr^[k] x / 3 ^ tOdd x k = x / 2 ^ k

/-- `P` is the peak of `x`: the path of `x` reaches `P` and never exceeds it. -/
def IsPeak (x P : Nat) : Prop :=
  (∃ i : Nat, syr^[i] x = P) ∧ ∀ s : Nat, syr^[s] x ≤ P

/-- `x` is the pioneer of the peak `P`: the smallest number whose peak is `P`. -/
def IsPioneer (x P : Nat) : Prop :=
  IsPeak x P ∧ ∀ y : Nat, y < x → ¬ IsPeak y P

/-- In plain words: If two pioneers (each the smallest starting number whose path tops out at its
peak) pass through a common value on the way up to their peaks, they are the same number.

**Pioneer climbs never share a value** (notes section 44). If a value lies on
pioneer `a`'s climb to its peak and on pioneer `b`'s climb to its peak, then `a = b`. -/
def pioneer_peaks : Prop :=
  ∀ a b Pa Pb v : Nat, IsPioneer a Pa → IsPioneer b Pb →
    (∃ s i, s ≤ i ∧ syr^[s] a = v ∧ syr^[i] a = Pa) →
    (∃ t j, t ≤ j ∧ syr^[t] b = v ∧ syr^[j] b = Pb) → a = b

/-- In plain words: 3 raised to the power 2^(j+1) leaves remainder 1 on division by 2^(j+3), so
powers of 3 repeat their pattern on each binary cycle.

**Powers of 3 repeat modulo powers of 2**: `3^(2^(j+1))` leaves remainder 1 on
division by `2^(j+3)`. -/
def three_pow_period : Prop :=
  ∀ j : Nat, 3 ^ 2 ^ (j + 1) % 2 ^ (j + 3) = 1

/-- In plain words: Starting just below 3^d times m, the first j + 3 steps go odd or even in exactly
the same pattern whether the run length is d or d + 2^(j+1).

**What follows a run is periodic in the run length** (notes section 49). After the
top `3^d · m − 1` of a run, the first `j + 3` steps take the same odd/even pattern for
the run lengths `d` and `d + 2^(j+1)`. -/
def run_periodic : Prop :=
  ∀ m d j i : Nat, i < j + 3 →
    syr^[i] (3 ^ (d + 2 ^ (j + 1)) * m - 1) % 2 = syr^[i] (3 ^ d * m - 1) % 2

/-- In plain words: For an even number e of at least 2, 2^e + 2 ends in exactly one more zero in
base 3 than e − 1 does.

**Base-3 zeros of 2^e + 2.** For every even `e ≥ 2`, the number of times 3
divides `2^e + 2` is one more than the number of times 3 divides `e − 1`.
(Lemma 1 of the all-even note in KokunoYumeto's collatz-workbench, stated there
as `ν₃((2^e + 2)/3) = ν₃(e − 1)`.) -/
def ternary_zeros_two_pow : Prop :=
  ∀ e : Nat, Even e → 2 ≤ e → multiplicity 3 (2 ^ e + 2) = multiplicity 3 (e - 1) + 1

/-- In plain words: Climb the ladder u, 4u + 1, 16u + 5, 64u + 21, … (each rung four times the one
before, plus one). Any 3^j rungs in a row land on every remainder on division by 3^j exactly once.

**Ladder remainders** (notes section 55). For every `j` and every starting rung `u`, each
remainder `r` below `3^j` is taken by exactly one of the first `3^j` rungs of the ladder
`x ↦ 4x + 1`. (These ladders are the numbers that reach a target by one odd step and a run of
halvings, notes sections 5 and 53; Applegate and Lagarias (1995) and Mazur (2026) use the fact
that they visit every remainder modulo `3^j`.) -/
def ladder_remainders : Prop :=
  ∀ j u r : Nat, r < 3 ^ j →
    ∃! i, i < 3 ^ j ∧ (fun x : Nat => 4 * x + 1)^[i] u % 3 ^ j = r

end RNS.CollatzLaws
