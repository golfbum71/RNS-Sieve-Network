/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.MertensThird.Conclusions
import RNSSolutions.Shared.WheelFacts
import Mathlib.Topology.Algebra.Order.Field            -- `Filter.Tendsto.div_atTop`
import Mathlib.Analysis.Normed.Group.Continuity        -- `squeeze_zero_norm'`
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Proofs for MertensThird

Imports claims only. `mertens_third_remainder` is an outside source (PNT+
`Mertens.E₃.abs_le`, copied word for word) and is not proved here.

`survivor_share_eq_exp_remainder_holds` is adapted from PNT+ `Mertens.prod_one_minus_div_prime_eq`
(PrimeNumberTheoremAnd, `PrimeNumberTheoremAnd/IEANTN/Mertens.lean`, commit
127b50e, Apache 2.0): the only change is the first step, matching the
network's wheels (primes below `⌊x⌋₊ + 1`) with PNT+'s primes in `Ioc 0 ⌊x⌋₊`.

The limit form: the remainder is at most a constant over the logarithm, so it
tends to 0; by the identity, the share times the logarithm is e to the minus
Euler's constant times e to the remainder, which tends to e to the minus
Euler's constant.
-/

namespace RNS.MertensThird

open Filter Topology

/-- The claim `survivor_share_eq_exp_remainder` (PNT+ blueprint Theorem 7.1.7). -/
theorem survivor_share_eq_exp_remainder_holds : survivor_share_eq_exp_remainder := by
  -- Take a point above 1.
  intro x hx
  -- Write the share as the product over the primes from 1 to x, which is how PNT+ writes it.
  unfold survivor_share
  rw [← WheelFacts.primesLE_eq_active_primes, Nat.primesLE_eq_filter_Ioc_zero]
  -- From here on, the PNT+ proof of `Mertens.prod_one_minus_div_prime_eq`.
  -- log x is positive.
  have hlog : 0 < Real.log x := Real.log_pos hx
  -- Each factor 1 − 1/p is positive (p is at least 2).
  have hpos : ∀ {p : ℕ}, p.Prime → (0 : ℝ) < 1 - 1 / p := fun {p} hp ↦ by
    have : (2 : ℝ) ≤ p := mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  -- Write everything as exponentials: e^(log(1 − 1/p)) = 1 − 1/p and e^(log log x) = log x.
  rw [E₃, Real.exp_add, Real.exp_add, Real.exp_sum, Real.exp_log hlog, Real.exp_neg,
    Finset.prod_congr rfl fun p hp ↦ Real.exp_log (hpos (Finset.mem_filter.mp hp).2)]
  -- Clear denominators.
  field_simp

/-- The claim `mertens_third_limit`, from the bound on the leftover term
(`mertens_third_remainder`) as a named hypothesis. -/
theorem mertens_third_limit_step (h : mertens_third_remainder) : mertens_third_limit := by
  -- The leftover term is at most C / log x.
  obtain ⟨C, hC⟩ := h
  -- So the leftover term tends to 0:
  have hE : Tendsto E₃ atTop (𝓝 0) := by
    -- it is squeezed by C / log x from 2 on,
    apply squeeze_zero_norm' (a := fun x => C / Real.log x)
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      rw [Real.norm_eq_abs]
      exact hC x hx
    -- and C / log x tends to 0.
    · exact Filter.Tendsto.div_atTop tendsto_const_nhds Real.tendsto_log_atTop
  -- Hence e^(−γ) × e^(leftover) tends to e^(−γ) × e^0 = e^(−γ).
  have h2 : Tendsto (fun x => Real.exp (-Real.eulerMascheroniConstant) * Real.exp (E₃ x))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant) * Real.exp 0)) :=
    ((Real.continuous_exp.tendsto 0).comp hE).const_mul _
  rw [Real.exp_zero, mul_one] at h2
  -- That expression equals share × log x from 1 on, by the identity above.
  unfold mertens_third_limit
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  show Real.exp (-Real.eulerMascheroniConstant) * Real.exp (E₃ x) =
    survivor_share x * Real.log x
  -- log x is not zero there.
  have hl : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  rw [survivor_share_eq_exp_remainder_holds x hx]
  rw [div_mul_cancel₀ _ hl]

end RNS.MertensThird

#print axioms RNS.MertensThird.survivor_share_eq_exp_remainder_holds
#print axioms RNS.MertensThird.mertens_third_limit_step
