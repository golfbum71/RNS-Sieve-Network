/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import RNSNetwork.Nodes.AlpogeRH.Conclusions
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.PrimeCounting

/-!
# VonKochBound — the Riemann hypothesis as an error term, against the Brocard window

Von Koch (1901): the Riemann hypothesis is equivalent to the prime count up to
`x` differing from the logarithmic integral by at most a constant times the
square root of `x` times the logarithm of `x`. Only the forward direction is
recorded here, and it is cited.

The proved claim compares sizes: for any positive constant `C`, once `x` is
past e^(4/C), `C` times the square root of `x` times its logarithm (von Koch's
form) is larger than four times the square root of `x`,
about the guaranteed length of the Brocard window (node
`BrocardWindowLength`). A count of primes in the window is at most its length,
so an error larger than the length can say nothing about it. This
compares two sizes only; it does not show that the Riemann hypothesis fails to
imply Brocard's conjecture.

Proofs: `RNSSolutions/VonKochBound.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.VonKochBound

/-- The offset logarithmic integral `Li(x)`, the integral of `1 / log t` from 2 to `x`. -/
noncomputable def offset_log_integral (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- In plain words: If the Riemann hypothesis is true, then counting the primes up to any point from
2 on misses the smooth estimate (the logarithmic integral) by at most a fixed constant times the
square root of the point times its logarithm (cited, not proved here).

**Von Koch's bound** (cited). If the Riemann hypothesis holds, the prime
count up to `x` is within a constant times the square root of `x` times its
logarithm of the logarithmic integral, for every `x` from 2 on. -/
def von_koch_bound : Prop :=
  RNS.AlpogeRH.riemann_hypothesis → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - offset_log_integral x| ≤ C * Real.sqrt x * Real.log x

/-- In plain words: For any positive constant C, once a number is bigger than e to the power 4/C,
four times its square root is smaller than C times its square root times its logarithm (with C = 1:
past e to the fourth, about 54.6).

**Von Koch's error term outgrows the Brocard window.** For any positive
constant `C`, once `x` is past e^(4/C), four times the square root of `x` (about
the Brocard window's length) is smaller than `C` times the square root of `x`
times its logarithm (von Koch's error term). -/
def four_mul_sqrt_lt_const_mul_sqrt_mul_log : Prop :=
  ∀ C x : ℝ, 0 < C → Real.exp (4 / C) < x → 4 * Real.sqrt x < C * Real.sqrt x * Real.log x

end RNS.VonKochBound
