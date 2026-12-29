/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.CeilingOvershoot.Conclusions
import Mathlib.Analysis.Real.Sqrt                      -- `Real.tendsto_sqrt_atTop`
import Mathlib.Topology.Algebra.GroupWithZero          -- `Filter.Tendsto.inv₀`
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Proofs for CeilingOvershoot

Imports claims only. A step from `MertensThird.mertens_third_limit` and
`PrimeNumberTheorem.prime_number_theorem`, both taken as named hypotheses.

Idea. The logarithm of the square root of `x` is half the logarithm of `x`.
So the share at the square root times `x` over the prime count is (share at
the square root times the logarithm of the square root) times 2 times (the
prime count times the logarithm of `x` over `x`) inverted. The first factor
tends to e to the minus Euler's constant (Mertens, along the square root), the
last to 1 (the prime number theorem, inverted).
-/

namespace RNS.CeilingOvershoot

open Filter Topology

/-- The claim `ceiling_overshoot`, from Mertens' third theorem
(`MertensThird.mertens_third_limit`) and the prime number theorem
(`PrimeNumberTheorem.prime_number_theorem`) as named hypotheses. -/
theorem ceiling_overshoot_step (hm : RNS.MertensThird.mertens_third_limit)
    (hp : RNS.PrimeNumberTheorem.prime_number_theorem) : ceiling_overshoot := by
  -- Write out the claim and both hypotheses as limits.
  unfold ceiling_overshoot
  unfold RNS.MertensThird.mertens_third_limit at hm
  unfold RNS.PrimeNumberTheorem.prime_number_theorem at hp
  -- Mertens at the square root of x: survivor share × log √x tends to e^(−γ).
  have h1 := hm.comp Real.tendsto_sqrt_atTop
  -- One over the prime number theorem's ratio tends to 1.
  have h2 := hp.inv₀ one_ne_zero
  -- Multiply: (share × log √x × 2) × (one over the prime ratio) tends to e^(−γ) × 2 × 1.
  have h3 := (h1.mul_const 2).mul h2
  -- That limit is the claimed 2e^(−γ).
  have hlim : Real.exp (-Real.eulerMascheroniConstant) * 2 * (1 : ℝ)⁻¹ =
      2 * Real.exp (-Real.eulerMascheroniConstant) := by ring
  rw [hlim] at h3
  -- Now show the claim's expression equals that product from 1 on, so the limits agree.
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  -- The product written out. (`show` unfolds the composition with the square root from `hm.comp`
  -- and the products from `Tendsto.mul`, into the shape the rewrites below act on.)
  show RNS.MertensThird.survivor_share (Real.sqrt x) * Real.log (Real.sqrt x) * 2 *
      ((Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x)⁻¹ =
    -- ... should equal share × x / (prime count).
    RNS.MertensThird.survivor_share (Real.sqrt x) * x / (Nat.primeCounting ⌊x⌋₊ : ℝ)
  -- log x is not zero from 1 on, and neither is x.
  have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hx0 : x ≠ 0 := by linarith
  -- log √x = (log x)/2, and flip the fraction being inverted.
  rw [Real.log_sqrt (by linarith), inv_div]
  -- If the prime count were 0 both sides are 0 ...
  by_cases hπ : (Nat.primeCounting ⌊x⌋₊ : ℝ) = 0
  · rw [hπ]
    simp
  -- ... otherwise clear denominators: the 2s and the logs cancel.
  · field_simp
    ring

end RNS.CeilingOvershoot

#print axioms RNS.CeilingOvershoot.ceiling_overshoot_step
