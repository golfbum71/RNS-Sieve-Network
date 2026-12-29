/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient

/-!
# BrunTitchmarshTauCeti — Brun-Titchmarsh in progressions (Tau Ceti) (outside source)

Tau Ceti (the AI-written Lean library of the Tau Ceti project) proves the Brun-Titchmarsh bound in progressions in `TauCeti/NumberTheory/SelbergSieve/BrunTitchmarsh.lean`, counting with `Chebyshev.primeCountAP` from `TauCeti/NumberTheory/Chebyshev/ResidueClass.lean`.

Tau Ceti builds with the Lean module system and its own Mathlib pin, so its
statements and definitions are copied here word for word, each statement taken
as a named hypothesis. Nothing is proved here.

Source: TauCetiProject/TauCeti at tag `main-2026-12-25`
(commit f4d86a5ada6bf2f8ccef9ea25041e6aafa12a58b).

No proof file: the claims are an outside source.
Metadata: `formalization.yaml`.
-/

open Finset

namespace RNS.BrunTitchmarshTauCeti

/-- The number `π(x; q, a)` of primes `p ≤ x` with `p ≡ a (mod q)`. Copied from Tau Ceti
(`Chebyshev.primeCountAP`). -/
noncomputable def primeCountAP (q : ℕ) (a : ZMod q) (x : ℝ) : ℕ :=
  #{p ∈ Nat.primesLE ⌊x⌋₊ | ((p : ℕ) : ZMod q) = a}

/-- In plain words: there is one constant such that, for any cycle length k, any position a on it and any x above k you pick, the primes up to x at position a number at most that constant times x over the totient of k times log of x over k.

**The Brun-Titchmarsh bound in progressions** (outside source; word for word Tau Ceti's
`TauCeti.exists_primeCountAP_le_mul_div_totient_mul_log`). -/
def prime_count_ap_le : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) [NeZero k] (a : ZMod k) (x : ℝ), (k : ℝ) < x →
    (primeCountAP k a x : ℝ) ≤ C * x / (k.totient * Real.log (x / k))

end RNS.BrunTitchmarshTauCeti
