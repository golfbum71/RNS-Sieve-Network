/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# PillaiBrauer — runs where no member is coprime to all the others

Pillai (1940) showed that among any 16 or fewer consecutive positive integers
one is coprime to all the others, and that for lengths 17 to 430 there are
runs where none is; Brauer (1941) showed such runs exist for every length from
17 on.

In RNS terms the bound 16 and the run of 17 sit on the wheels up to 13. Two
members of a run of 16 share a factor only through a wheel below 16, so only
the wheels 2, 3, 5, 7, 11, 13 matter; and a run of 17 where every member
shares a wheel with another member is a setting of those six wheels, which
repeats with their combined cycle 30030. Brauer's every-length theorem needs
larger wheels and is not stated here.

Stated here:
* `pillai_sixteen` — the "at most 16" half (Pillai), proved by a
  kernel-checked pass over all positions of the cycle 30030;
* `pillai_witness_17` — the run 2184, ..., 2200: every member shares one of
  the wheels 2, 3, 5, 7, 11, 13 with another member (a finite check);
* `pillai_witness_17_repeats` — shifting that run by any multiple of the
  cycle 30030 keeps the property, so there are infinitely many such runs.

Proofs: `RNSSolutions/PillaiBrauer.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.PillaiBrauer

/-- The six wheels up to 13. -/
def small_wheels : Finset Nat := {2, 3, 5, 7, 11, 13}

/-- In plain words: In any run of 1 to 16 consecutive numbers, some member shares no factor with any
other member (Pillai's theorem; here the run may also start at 0).

**Pillai's theorem**. Any run of between 1 and 16 consecutive natural
numbers contains a member coprime to every other member. Pillai states it for
positive integers; the run starting at 0 is included here as well. -/
def pillai_sixteen : Prop :=
  ∀ n k : Nat, 1 ≤ k → k ≤ 16 →
    ∃ i < k, ∀ j < k, j ≠ i → Nat.Coprime (n + i) (n + j)

/-- In plain words: In the run 2184, ..., 2200 of 17 numbers, every member shares one of the wheels
2, 3, 5, 7, 11, 13 with some other member.

**The run of 17 from 2184.** Each of 2184, ..., 2200 shares one of the
wheels 2, 3, 5, 7, 11, 13 with some other member of the run. -/
def pillai_witness_17 : Prop :=
  ∀ i < 17, ∃ j < 17, j ≠ i ∧ ∃ p ∈ small_wheels, p ∣ 2184 + i ∧ p ∣ 2184 + j

/-- In plain words: Moving that run up by any whole number of cycles of 30030 gives another run of
17 where no member is free of all the others.

**The run repeats with the cycle.** For every number of cycles `m`, in the
run of 17 starting at `30030 * m + 2184` no member is coprime to all the
others. -/
def pillai_witness_17_repeats : Prop :=
  ∀ m : Nat, ∀ i < 17, ∃ j < 17, j ≠ i ∧
    1 < Nat.gcd (30030 * m + 2184 + i) (30030 * m + 2184 + j)

end RNS.PillaiBrauer
