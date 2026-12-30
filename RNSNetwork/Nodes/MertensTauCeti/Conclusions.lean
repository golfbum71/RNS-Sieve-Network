/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# MertensTauCeti — Mertens' third theorem, uniform (Tau Ceti) (outside source)

Tau Ceti (the AI-written Lean library of the Tau Ceti project) proves Mertens' third theorem, as a limit and with a uniform error, in `TauCeti/NumberTheory/Mertens/Basic.lean`.

Tau Ceti builds with the Lean module system and its own Mathlib pin, so its
statements are copied here word for word, each statement taken
as a named hypothesis. Nothing is proved here.

Source: TauCetiProject/TauCeti at tag `main-2026-12-25`
(commit f4d86a5ada6bf2f8ccef9ea25041e6aafa12a58b).

No proof file: the claims are an outside source.
Metadata: `formalization.yaml`.
-/

open Filter Topology

namespace RNS.MertensTauCeti


/-- In plain words: as the bound x grows, the share of numbers escaping every prime wheel up to x, times log x, tends to e to the minus Euler's constant.

**Mertens' third theorem** (outside source; word for word Tau Ceti's
`TauCeti.tendsto_prod_primesLE_one_sub_inv_mul_log`). -/
def mertens_third_limit : Prop :=
  Tendsto (fun x : ℝ ↦ (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)) * Real.log x)
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))

/-- In plain words: there is one constant such that, for any x at least 2 you pick, the share of numbers escaping every prime wheel up to x differs from e to the minus Euler's constant over log x by at most that constant over log squared x.

**Mertens' third theorem with a uniform error** (outside source; word for word Tau Ceti's
`TauCeti.exists_abs_prod_primesLE_one_sub_inv_sub_exp_neg_div_log_le`). -/
def mertens_third_uniform : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |(∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (p : ℝ)⁻¹)) -
        Real.exp (-Real.eulerMascheroniConstant) / Real.log x| ≤ C / Real.log x ^ 2

end RNS.MertensTauCeti
