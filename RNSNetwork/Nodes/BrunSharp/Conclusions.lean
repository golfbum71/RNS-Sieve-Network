/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunTwinBound.Conclusions

/-!
# BrunSharp — Brun's twin bound with log log squared

Brun's own 1919 bound: from some point on, the twin prime pairs up to `N` are
at most a constant times `N` times (log log `N` over log `N`) squared. The
true count is believed to be about a constant times `N` over log `N` squared,
so this misses only by log log `N` squared.

The choice of wheels and stopping point (Ford, Section 1.11.1): with `ℓ` the
logarithm of `N` and `λ` the logarithm of `ℓ`, take the wheels below `e` to the
`ℓ / (16 λ)` (that is, up to `N` to the one over 16 log log `N`) and stop
inclusion–exclusion after the sets of about `8 λ` wheels. Then the product of
one minus each twin share is at most 512 (λ / ℓ) squared, and each of the
truncation error, the sieve's error term and the small positions is at most
`N` over `ℓ` squared.

`BrunAnalytic` makes the same four-part argument with larger wheels and gets
`N` over log `N` to the three halves.

Proof: `RNSSolutions/BrunSharp.lean`. Rests on `BrunTwinBound`,
`BrunTruncation`, `BrunAnalytic` (the twin product for the wheels below `L`)
and `MertensSecond`. Metadata: `formalization.yaml`.
-/

namespace RNS.BrunSharp

open RNS.BrunTwinBound

/-- In plain words: From some point on, the number of twin prime pairs up to N is at most a fixed
constant times N times (log log N divided by log N) squared.

**Brun's twin bound with log log squared.** -/
def twin_count_loglog : Prop :=
  ∃ C N₀ : ℝ, ∀ N : Nat, N₀ ≤ (N : ℝ) →
    (twin_prime_count N : ℝ) ≤ C * N * (Real.log (Real.log N) / Real.log N) ^ 2

end RNS.BrunSharp
