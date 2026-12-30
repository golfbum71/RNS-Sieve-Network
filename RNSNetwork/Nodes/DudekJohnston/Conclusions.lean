/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc   -- `ArithmeticFunction.cardFactors`
import RNSNetwork.Vocabulary

/-!
# DudekJohnston — a near-prime between every pair of squares

Between every two consecutive squares there is a number with at most four
prime factors, counted with repetition. This is a proved weakening (preprint arXiv:2501.18048)
of Legendre's conjecture, which asks for a prime there.

Source: Adrian W. Dudek and Daniel R. Johnston, *Almost primes between all
squares*, arXiv:2501.18048 (2025), Theorem 1.2.

**This node is cited, not proved in Lean.** The statement below is precise;
its justification is the paper, recorded in `formalization.yaml`. There is
deliberately no proof file and no `sorry`: the network records what the claim
rests on (a proof in a preprint) instead of pretending to have checked it.
-/

namespace RNS.DudekJohnston

/-- In plain words: Between any two consecutive squares there is a number with at most four prime
factors (cited).

**Dudek–Johnston, Theorem 1.2** (cited): for every n from 1 on, some number
strictly between n² and (n + 1)² has at most four prime factors, counted with
repetition (Mathlib's `ArithmeticFunction.cardFactors`, written Ω). -/
def dudek_johnston_statement : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ a, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors a ≤ 4

end RNS.DudekJohnston
