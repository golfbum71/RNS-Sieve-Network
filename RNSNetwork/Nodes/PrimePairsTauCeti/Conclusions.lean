/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# PrimePairsTauCeti — prime pairs at any shift, uniformly (Tau Ceti) (outside source)

Tau Ceti (the AI-written Lean library of the Tau Ceti project) proves Selberg's upper bound for prime pairs uniformly in the shift and the bound, in `TauCeti/NumberTheory/SelbergSieve/Prime/Pairs.lean`.

Tau Ceti builds with the Lean module system and its own Mathlib pin, so its
statements are copied here word for word, each statement taken
as a named hypothesis. Nothing is proved here.

Source: TauCetiProject/TauCeti at tag `main-2026-12-25`
(commit f4d86a5ada6bf2f8ccef9ea25041e6aafa12a58b).

No proof file: the claims are an outside source.
Metadata: `formalization.yaml`.
-/

open Finset

namespace RNS.PrimePairsTauCeti


/-- In plain words: there is one constant such that, for any nonzero shift c and any bound x of at least 0 you pick, the numbers n up to x with n and |n - c| both prime number at most that constant times the shift's correction factor times x over log squared x.

**Selberg's upper bound for prime pairs** (outside source; word for word Tau Ceti's
`TauCeti.exists_card_filter_prime_and_prime_sub_le_mul_div_log_sq`). -/
def prime_pairs_le : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ c : ℤ, c ≠ 0 → ∀ x : ℝ, 0 ≤ x →
    (#{n ∈ Ioc 0 ⌊x⌋₊ | n.Prime ∧ (((n : ℕ) : ℤ) - c).natAbs.Prime} : ℝ) ≤
      C * (∏ p ∈ c.natAbs.primeFactors with p ≠ 2, ((p : ℝ) - 1) / (p - 2)) * x /
        Real.log x ^ 2

end RNS.PrimePairsTauCeti
