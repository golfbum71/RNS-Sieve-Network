/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Defs

/-!
# BrunSieveTauCeti — Brun's combinatorial sieve brackets (Tau Ceti) (outside source)

Tau Ceti (the AI-written Lean library of the Tau Ceti project) proves Brun's combinatorial sieve inequalities in `TauCeti/NumberTheory/SelbergSieve/Combinatorial.lean`.

Tau Ceti builds with the Lean module system and its own Mathlib pin, so its
statements and definitions are copied here word for word, each statement taken
as a named hypothesis. Nothing is proved here.

Source: TauCetiProject/TauCeti at tag `main-2026-12-25`
(commit f4d86a5ada6bf2f8ccef9ea25041e6aafa12a58b).

No proof file: the claims are an outside source.
Metadata: `formalization.yaml`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RNS.BrunSieveTauCeti

/-- Brun's prefix conditions of parity `ε` on a finite set `S` of primes: listing `S` as
`p₁ > ⋯ > p_r`, the prime `p_m` satisfies `p_m ^ β * (p₁ ⋯ p_m) < y` whenever `m ≡ ε (mod 2)`.
Copied from Tau Ceti (`TauCeti.IsBrunAdmissible`). -/
def IsBrunAdmissible (y β : ℝ) (ε : ZMod 2) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ((#{q ∈ S | p ≤ q} : ℕ) : ZMod 2) = ε →
    (p : ℝ) ^ β * ∏ q ∈ S with p ≤ q, (q : ℝ) < y

/-- Brun's coefficient: `μ(d)` if `d` is a positive divisor of `P` whose prime factors satisfy
the prefix conditions of parity `ε`, and `0` otherwise. Copied from Tau Ceti
(`TauCeti.brunCoeff`). -/
noncomputable def brunCoeff (P : ℕ) (y β : ℝ) (ε : ZMod 2) (d : ℕ) : ℝ :=
  open scoped Classical in
  if d ∈ P.divisors ∧ IsBrunAdmissible y β ε d.primeFactors then (μ d : ℝ) else 0

/-- In plain words: for any sieve setup and any level y and parameter beta you pick, the survivors are at most the sum over divisors of Brun's upper coefficient times the weight of the multiples of that divisor.

**Brun's upper bound** (outside source; word for word Tau Ceti's
`BoundingSieve.siftedSum_le_sum_brunCoeff_one_mul_multSum`). -/
def brun_upper : Prop :=
  ∀ (s : BoundingSieve) (y β : ℝ),
    s.siftedSum ≤ ∑ d ∈ s.prodPrimes.divisors, brunCoeff s.prodPrimes y β 1 d * s.multSum d

/-- In plain words: for any sieve setup and any level y and parameter beta you pick, the sum over divisors of Brun's lower coefficient times the weight of the multiples of that divisor is at most the survivors.

**Brun's lower bound** (outside source; word for word Tau Ceti's
`BoundingSieve.sum_brunCoeff_zero_mul_multSum_le_siftedSum`). -/
def brun_lower : Prop :=
  ∀ (s : BoundingSieve) (y β : ℝ),
    ∑ d ∈ s.prodPrimes.divisors, brunCoeff s.prodPrimes y β 0 d * s.multSum d ≤
      s.siftedSum

/-- In plain words: for any product of wheels whose primes are all below a level y you pick above 1, and any beta at least 1, every divisor with a nonzero Brun coefficient is below y.

**Brun's coefficients live below the level** (outside source; word for word Tau Ceti's
`TauCeti.lt_of_brunCoeff_ne_zero`). -/
def brun_support : Prop :=
  ∀ {P d : ℕ} {y β : ℝ} {ε : ZMod 2}, 1 < y → 1 ≤ β →
    (∀ p ∈ P.primeFactors, (p : ℝ) < y) → brunCoeff P y β ε d ≠ 0 → (d : ℝ) < y

end RNS.BrunSieveTauCeti
