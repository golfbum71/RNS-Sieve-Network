/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.CollatzHub.Conclusions
import Mathlib.Data.Nat.Log

/-!
# TerrasStoppingTime — Terras (1976), the coefficient stopping time

R. Terras, *A stopping time problem on the positive integers*, Acta Arithmetica
30 (1976), 241–252. Terras uses the one-digit step `syr` of `CollatzHub`
(halve an even number, send an odd number `x` to `(3x + 1)/2`) and compares the
number reached after `k` steps with the start in two ways:

* the **stopping time**: the first step where the number is below its start;
* the **coefficient stopping time**: the first step where the growth factor
  `3^(odd steps) / 2^(steps)` falls below 1 (the number with the +1s ignored).

Stated here, following Terras:

* `terras_values` (his Theorem 2.1 and Corollary 2.5): a step count can be a
  coefficient stopping time exactly when Terras's test holds, which only looks
  at powers of 2 and 3: the largest power of 3 not above `2^k` must be above
  `2^(k-1)`. No residue search is needed to decide it;
* `shape_realized` (the existence half of his Theorem 1.2): every pattern of
  odd and even steps of length `n` is taken by some ending below `2^n`;
* `coeff_stop_coset` (his Proposition 1.6): the coefficient stopping time is
  fixed on the whole residue class modulo `2^k`;
* `coeff_stop_le_stop` (his Proposition 1.8): the coefficient stopping time
  never comes after the stopping time;
* `paradox_block` (the finite-block law for paradoxical sequences, in the sense
  of Rozier and Terracol): along a residue class modulo `2^j`, a pattern whose
  growth factor is below 1 comes back up to its start exactly on an initial
  block of the class, whose length is set by the gap `2^j - 3^(odd steps)`.

His Conjecture 2.9, that the two stopping times agree for every start from 2
on, is stated and never claimed (`terras_coefficient_conjecture`).

Proofs: `RNSSolutions/TerrasStoppingTime.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.TerrasStoppingTime

open RNS.CollatzHub

/-- `k` is the **coefficient stopping time** of `x`: after `k` one-digit steps the
growth factor `3^(odd steps) / 2^k` is below 1 for the first time (from step 1 on). -/
def IsCoeffStop (x k : Nat) : Prop :=
  1 ≤ k ∧ 3 ^ tOdd x k < 2 ^ k ∧ ∀ i : Nat, 1 ≤ i → i < k → 2 ^ i < 3 ^ tOdd x i

/-- `k` is the **stopping time** of `x`: after `k` one-digit steps the number is
below its start for the first time. -/
def IsStop (x k : Nat) : Prop :=
  1 ≤ k ∧ syr^[k] x < x ∧ ∀ i : Nat, 1 ≤ i → i < k → x ≤ syr^[i] x

/-- **Terras's test** for a step count `k` (his Theorem 2.1(c)): `k = 1`, or the
largest power of 3 not above `2^k` is above `2^(k-1)`. (`Nat.log 3 (2^k)` is
Terras's `⌊k·ln 2 / ln 3⌋`.) -/
def TerrasTest (k : Nat) : Prop :=
  k = 1 ∨ 2 ^ (k - 1) < 3 ^ Nat.log 3 (2 ^ k)

/-- In plain words: Every pattern of odd and even Collatz steps of length n is followed by some
starting number below 2^n (the existence half of Terras's Theorem 1.2).

**Every shape has an ending** (the existence half of Terras's Theorem 1.2).
For any choice of odd and even steps and any length `n`, some number below `2^n`
takes exactly those first `n` steps. -/
def shape_realized : Prop :=
  ∀ (s : Nat → Bool) (n : Nat), ∃ r : Nat, r < 2 ^ n ∧
    ∀ i : Nat, i < n → (syr^[i] r % 2 = 1 ↔ s i = true)

/-- In plain words: A step count k is the coefficient stopping time of some number exactly when k is
1, or the largest power of 3 not above 2^k is bigger than 2^(k−1) (Terras, Theorem 2.1 and
Corollary 2.5).

**The values of the coefficient stopping time** (Terras, Theorem 2.1 and
Corollary 2.5). A step count `k` is the coefficient stopping time of some
number exactly when Terras's test holds. The counts that fail start
3, 6, 9, 11, 14, 17, 19, 22, ... (Terras's Table B). -/
def terras_values : Prop :=
  ∀ k : Nat, (∃ x : Nat, IsCoeffStop x k) ↔ TerrasTest k

/-- In plain words: If k is the coefficient stopping time of a number, it is also the coefficient
stopping time of every number with the same remainder on division by 2^k (Terras, Proposition
1.6).

**Fixed on the residue class** (Terras, Proposition 1.6). If `k` is the
coefficient stopping time of `x`, it is also the coefficient stopping time of every
number with the same remainder on division by `2^k`. -/
def coeff_stop_coset : Prop :=
  ∀ x k q : Nat, IsCoeffStop x k → IsCoeffStop (x + 2 ^ k * q) k

/-- In plain words: The coefficient stopping time never comes after the stopping time (Terras,
Proposition 1.8).

**The coefficient stopping time comes first** (Terras, Proposition 1.8). -/
def coeff_stop_le_stop : Prop :=
  ∀ x j k : Nat, IsCoeffStop x j → IsStop x k → j ≤ k

/-- **Terras's conjecture** (his Conjecture 2.9, the coefficient stopping time
conjecture), stated only, never claimed. For every start from 2 on, the number is
below its start at the coefficient stopping time. Together with
`coeff_stop_le_stop` this says the two stopping times are equal; and when there is
no coefficient stopping time there is no stopping time either. Open. -/
def terras_coefficient_conjecture : Prop :=
  ∀ x k : Nat, 2 ≤ x → IsCoeffStop x k → syr^[k] x < x

/-- In plain words: Along a residue class modulo 2^j whose step pattern shrinks (3^(odd steps) below
2^j), the members that come back up to at least their start after j steps are exactly an initial
block of the class, so there are only finitely many.

**The finite-block law for paradoxical sequences.** Fix an ending `r` and a
length `j` whose growth factor `3^(odd steps) / 2^j` is below 1. Every number
`r + 2^j · t` takes the same `j` steps (the carry law), and it comes back up to or
above its start after those steps exactly when `r + (2^j - 3^(odd steps)) · t` is
at most the number `r` reaches. So the members where the pattern is paradoxical
form an initial block of the class, and there are only finitely many of them:
each next member starts `2^j` higher but lands only `3^(odd steps)` higher. -/
def paradox_block : Prop :=
  ∀ j r t : Nat, 3 ^ tOdd r j < 2 ^ j →
    (r + 2 ^ j * t ≤ syr^[j] (r + 2 ^ j * t) ↔ r + (2 ^ j - 3 ^ tOdd r j) * t ≤ syr^[j] r)

end RNS.TerrasStoppingTime
