/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSSolutions.Shared.GrowthFacts
import RNSNetwork.Nodes.Admissibility.Conclusions
import RNSNetwork.Nodes.SingularSeries.Conclusions
import RNSNetwork.Nodes.HardyLittlewood.Conclusions

/-!
# Proof for HardyLittlewood

Imports claims, and the shared routine facts in `RNSSolutions.Shared.GrowthFacts`. The conclusion is proved as a step from
`SingularSeries.hardy_littlewood_constant_pos` (`h_pos`) and
`Admissibility.zero_two_admissible` (`h_adm`). The open conjecture itself is
not assumed by the step: it is the hypothesis of the conclusion.

Tactic proof: from `twinPrimeConjectureImpliesInfiniteTwinPrimes` in the
`HardyLittlewood` repository, with the positivity and admissibility facts
supplied by `h_pos` and `h_adm`.

Idea: for any admissible pattern the predicted main term tends to infinity
(the constant is positive, and the bound over a power of its logarithm grows
without limit); a count asymptotically equivalent to it must tend to infinity
too; but finitely many prime patterns would cap the count. The twin pattern
{0, 2} is the case used by the claim.
-/

namespace RNS.HardyLittlewood

open RNS.GrowthFacts

/-- **Step.** For an admissible pattern with at least one offset, the predicted count grows
without bound. -/
theorem main_term_tendsto_atTop
    (h_pos : RNS.SingularSeries.hardy_littlewood_constant_pos)
    (T : Finset Nat) (hT : is_admissible T) (hk : 1 ≤ T.card) :
    Filter.Tendsto (fun N : ℕ => hardy_littlewood_main_term T N) Filter.atTop
      Filter.atTop := by
  -- The Hardy-Littlewood constant of an admissible pattern is positive.
  have hconst := h_pos T hT hk
  -- The prediction is constant × N / (log N)^(number of offsets).
  unfold hardy_littlewood_main_term
  -- A positive constant times something going to infinity goes to infinity.
  have hmain := (tendsto_natCast_div_log_pow_atTop T.card).const_mul_atTop hconst
  simp only [← mul_div_assoc] at hmain
  exact hmain

/-- **Step, for every admissible pattern with at least one offset.** If the Hardy–Littlewood conjecture holds for an admissible
pattern with at least one offset, the pattern has infinitely many prime starts. -/
theorem infinite_tuples_of_hardy_littlewood
    (h_pos : RNS.SingularSeries.hardy_littlewood_constant_pos)
    (T : Finset Nat) (hT : is_admissible T) (hk : 1 ≤ T.card)
    (h : hardy_littlewood_conjecture T) :
    {n : ℕ | ∀ t ∈ T, (n + t).Prime}.Infinite :=
  -- The actual count grows like the prediction, which grows without bound,
  -- and it counts prime starts only.
  infinite_of_tendsto_count (actual_tuple_count T)
    (fun _ => ⟨_, rfl, fun _ hn => (Finset.mem_filter.mp hn).2⟩)
    (h.tendsto_atTop_iff.mpr (main_term_tendsto_atTop h_pos T hT hk))

/-- The claim `infinite_twin_primes_of_hardy_littlewood_conjecture`.

**Step:** positivity of the constant and admissibility of {0, 2} imply that
the Hardy–Littlewood conjecture for the twin pattern would give infinitely
many twin primes. It is the case {0, 2} of `infinite_tuples_of_hardy_littlewood`. -/
theorem infinite_twin_primes_of_hardy_littlewood_conjecture_step
    (h_pos : RNS.SingularSeries.hardy_littlewood_constant_pos)
    (h_adm : RNS.Admissibility.zero_two_admissible) :
    infinite_twin_primes_of_hardy_littlewood_conjecture := by
  intro h
  -- Every start of the twin pattern is a twin prime.
  refine Set.Infinite.mono (fun n hn => ?_)
    (infinite_tuples_of_hardy_littlewood h_pos ({0, 2} : Finset Nat) h_adm (by decide) h)
  exact ⟨by simpa using hn 0 (by simp), hn 2 (by simp)⟩

end RNS.HardyLittlewood

#print axioms RNS.HardyLittlewood.infinite_twin_primes_of_hardy_littlewood_conjecture_step
