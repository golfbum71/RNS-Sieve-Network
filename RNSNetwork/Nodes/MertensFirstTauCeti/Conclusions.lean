/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# MertensFirstTauCeti — Mertens' first theorem, explicit (Tau Ceti) (outside source)

Tau Ceti (the AI-written Lean library of the Tau Ceti project) proves Mertens' first theorem with an
explicit constant in `TauCeti/NumberTheory/Chebyshev/Mertens/Basic.lean`: the sum of log p / p over
the primes up to x is at most log x + log 4 + 4, for every x at least 1.

Tau Ceti builds with the Lean module system and its own Mathlib pin, so its
statements are copied here word for word, each statement taken
as a named hypothesis. Nothing is proved here.

Source: TauCetiProject/TauCeti at tag `main-2026-12-25`
(commit f4d86a5ada6bf2f8ccef9ea25041e6aafa12a58b).

No proof file: the claims are an outside source.
Metadata: `formalization.yaml`.
-/

namespace RNS.MertensFirstTauCeti

/-- In plain words: for any x at least 1, the sum over the prime wheels up to x of log p / p is at
most log x + log 4 + 4.

**Mertens' first theorem, explicit upper bound** (outside source; word for word Tau Ceti's
`Chebyshev.sum_primesLE_log_div_le`). -/
def mertens_first_upper : Prop :=
  ∀ x : ℝ, 1 ≤ x →
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p ≤ Real.log x + (Real.log 4 + 4)

end RNS.MertensFirstTauCeti
