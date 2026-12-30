/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import RNSNetwork.Vocabulary

/-!
# LottPonagandla — polynomial progressions in the generalized twin primes (cited)

Andrew Lott and Nagendar Reddy Ponagandla (arXiv:2505.17375, 2025), Corollary
1.2: there is one gap `b` of at most 246 such that, for every finite list of
integer polynomials vanishing at 0, some `x, y` make every `x + P(y)` and every
`x + P(y) + b` prime. The gap is chosen once, before the polynomials.

Their proof freezes the small wheels (the W-trick): it fixes the start on a
position of the cycle of the small wheels that blocks neither `n` nor `n + b`,
and steps by multiples of that cycle, so every frozen wheel stays put. The
larger wheels are handled by averaging (a pseudorandom majorant built from
Maynard's sieve weights, then transference), not wheel by wheel. That is the
frozen-wheel picture of `TwinLift` carried into a theorem of a preprint
(arXiv:2505.17375); the
averaging step is where the paper leaves the wheel picture.

**This node is cited, not proved in Lean.** The statement below is precise;
its justification is the paper, recorded in `formalization.yaml`. There is no
proof file and no `sorry`.
-/

namespace RNS.LottPonagandla

/-- An integer is prime in the ordinary sense: positive, and its absolute
value is a prime number. -/
def isPrimeInt (z : Int) : Prop := 0 < z ∧ z.natAbs.Prime

/-- In plain words: Some gap b from 1 to 246 works for every finite list of integer polynomials that are
0 at 0: for some positive x and y, every x + P(y) and x + P(y) + b is prime (cited).

**Lott–Ponagandla, Corollary 1.2** (cited): some gap `b` from 1 to 246
works for every finite list of integer polynomials vanishing at 0. -/
def lott_ponagandla_statement : Prop :=
  ∃ b : Nat, 1 ≤ b ∧ b ≤ 246 ∧
    ∀ (t : Nat) (P : Fin t → Polynomial Int), (∀ j, (P j).eval 0 = 0) →
      ∃ x y : Nat, 0 < x ∧ 0 < y ∧ ∀ j,
        isPrimeInt ((x : Int) + (P j).eval (y : Int)) ∧
        isPrimeInt ((x : Int) + (P j).eval (y : Int) + b)

end RNS.LottPonagandla
