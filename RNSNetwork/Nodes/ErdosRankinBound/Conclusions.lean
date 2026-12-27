/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# ErdosRankinBound — Rankin's bound for the longest blocked run (Erdős–Rankin, stage 2)

For all large `x`, some choice of one blocked position per wheel up to `x`
blocks a run of at least

  `x · log x · log log log x / (log log x)² / 4000`

consecutive numbers: the blocked-run form, on the wheels, of Rankin's 1938
bound, with the constant 1/4000 written into the claim. `BlockingRuns` (not
joined here) turns a blocked run into a lower bound for Jacobsthal's function
of the primorial of `x` and for the longest gap between survivors.

The construction is `ErdosRankin`'s, with the sizes (Ford, Section 8.2.1, with
the middle band shortened): the tiny wheels up to `(log x)^20`, the middle
wheels up to `z = x^(log log log x / (10 log log x))`, and the stretch from
`x + 1` to `y = x log x log log log x / (1000 (log log x)²)`. The counts that
`ErdosRankin` asks for come from the prime number theorem (the primes of the
stretch, and those above a quarter of `x`), Mertens' third theorem (the
product over the middle wheels) and `BandSmoothCount` (the numbers built from
the middle wheels, at most `y / (log x)³`).

Proof: `RNSSolutions/ErdosRankinBound.lean`. Rests on `ErdosRankin`,
`BandSmoothCount`, `PrimeNumberTheorem`, `MertensTauCeti` and `MertensSecond`.
Metadata: `formalization.yaml`.
-/

namespace RNS.ErdosRankinBound

/-- In plain words: There is a starting point past which, for every x, some choice of one blocked
position per wheel up to x blocks a run of at least x · log x · log log log x / (log log x)² / 4000
consecutive numbers.

**Rankin's bound for the longest blocked run.** -/
def erdos_rankin_bound : Prop :=
  ∃ X0 : ℕ, ∀ x : ℕ, X0 ≤ x → ∃ L : ℕ,
    1 / 4000 * x * Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x) ^ 2 ≤ L ∧
    ∃ (b : ∀ q : active_primes (x + 1), ZMod (q : ℕ)) (s : ℕ), ∀ i < L,
      ∃ q : active_primes (x + 1), ((s + i : ℕ) : ZMod (q : ℕ)) = b q

end RNS.ErdosRankinBound
