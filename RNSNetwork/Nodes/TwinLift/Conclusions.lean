/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# TwinLift — every viable twin position survives the next wheel

Freeze any set of wheels and pick a position on their combined cycle (length
`M`) where a twin pair is not blocked. Adding the next wheel `q` (a prime of
at least 5 that does not divide `M`) splits that position into `q` copies,
`r + k * M` for `k = 0, 1, …, q - 1`. Exactly two copies are blocked on the new
wheel, one where the first number of the pair sits on its blocker and one
where the second does (`twin_lift_two_blocked`), so exactly `q - 2` copies
stay open on the new wheel (`twin_lift_count`). Since `q - 2` is at least 3,
the unformalized consequence (each copy keeps the frozen readings, and the step
repeats at every level) is that no viable twin position ever dies out.

This is the local half only. It says nothing about whether a viable position
lands on a number whose larger wheels are also clear, so it does not by
itself give infinitely many twin primes.

Proof: `RNSSolutions/TwinLift.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.TwinLift

/-- In plain words: When a new prime wheel q (5 or more) is added, the q copies of a frozen twin
position under the new wheel include exactly two, at different copies, where q blocks the twin
pair.

**Exactly two copies are blocked.** For a prime `q` of at least 5 that
does not divide the frozen cycle length `M`, among the copies `r + k * M` with
`k` below `q`, the new wheel blocks the pair (the copy or the copy plus 2) at
exactly two values of `k`, and they are different. -/
def twin_lift_two_blocked : Prop :=
  ∀ q : Nat, q.Prime → 5 ≤ q → ∀ M r : Nat, ¬ q ∣ M →
    ∃ k₀ k₁ : Nat, k₀ < q ∧ k₁ < q ∧ k₀ ≠ k₁ ∧
      ∀ k : Nat, k < q →
        ((q ∣ r + k * M ∨ q ∣ r + k * M + 2) ↔ (k = k₀ ∨ k = k₁))

/-- In plain words: Exactly q − 2 of those q copies stay open for the twin pair on the new wheel.

**Exactly `q - 2` copies stay viable.** Under the same conditions, the
number of copies `r + k * M` (with `k` below `q`) at which the new wheel
blocks neither number of the pair is `q - 2`. -/
def twin_lift_count : Prop :=
  ∀ q : Nat, q.Prime → 5 ≤ q → ∀ M r : Nat, ¬ q ∣ M →
    ((Finset.range q).filter
      (fun k => ¬ q ∣ r + k * M ∧ ¬ q ∣ r + k * M + 2)).card = q - 2

end RNS.TwinLift
