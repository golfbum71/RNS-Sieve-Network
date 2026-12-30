/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.AlpogeRH.Conclusions

/-!
# PrimeGapCMS — a prime within 22/25 of √x log x (cited)

Carneiro, Milinovich and Soundararajan (2019): if the Riemann hypothesis
holds, then for every `x` from 4 on there is a prime from `x` up to `x` plus
22/25 times the square root of `x` times the logarithm of `x`. Cited, not
reproduced in Lean. With the Riemann hypothesis proved (`AlpogeRH`), the
bound holds outright, but the step from the Riemann hypothesis to the bound
is not formalized here.

Metadata: `formalization.yaml`.
-/

namespace RNS.PrimeGapCMS

/-- In plain words: If the Riemann hypothesis is true, then from 4 on there is always a prime
between x and x plus 22/25 of the square root of x times log x (cited).

**A prime in every window of length 22/25 √x log x** (cited). If the
Riemann hypothesis holds, every `x` from 4 on has a prime `q` with
`x ≤ q ≤ x + 22/25 · √x · log x`. This is the forward interval of the source: Theorem 5 of
arXiv:1708.04122 (Comment. Math. Helv. 94 (2019)) reads, assuming the Riemann hypothesis, that for
`x ≥ 4` there is always a prime in the interval `[x, x + 22/25 √x log x]`; equivalently, the gap
after each prime `p > 3` is at most `22/25 √p log p`. -/
def cms_prime_gap : Prop :=
  RNS.AlpogeRH.riemann_hypothesis → ∀ x : ℝ, 4 ≤ x →
    ∃ q : ℕ, q.Prime ∧ x ≤ q ∧ (q : ℝ) ≤ x + 22 / 25 * Real.sqrt x * Real.log x

end RNS.PrimeGapCMS
