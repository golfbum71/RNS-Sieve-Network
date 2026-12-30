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

If the Hardy–Littlewood conjecture holds for a pattern whose constant is
positive, the pattern has infinitely many prime starts: the predicted count,
the constant times N over a power of log N, grows without bound, so a count
asymptotically equal to it does too, and finitely many prime starts would cap
the count. For the twin pattern {0, 2} the constant is positive because the
pattern is admissible (`SingularSeries.hardy_littlewood_constant_pos` and
`Admissibility.zero_two_admissible`), which gives the claim.
-/

namespace RNS.HardyLittlewood

open RNS.GrowthFacts

/-- **Step.** For a pattern whose Hardy–Littlewood constant is positive, the predicted count
grows without bound. -/
theorem tendsto_hardy_littlewood_main_term_atTop (T : Finset Nat)
    (hconst : 0 < hardy_littlewood_constant T) :
    Filter.Tendsto (fun N : ℕ => hardy_littlewood_main_term T N) Filter.atTop
      Filter.atTop := by
  -- The prediction is constant × N / (log N)^(number of offsets).
  unfold hardy_littlewood_main_term
  -- A positive constant times something going to infinity goes to infinity.
  have hmain := (tendsto_natCast_div_log_pow_atTop T.card).const_mul_atTop hconst
  simp only [← mul_div_assoc] at hmain
  exact hmain

/-- **Step.** If the Hardy–Littlewood conjecture holds for a pattern whose constant is positive,
the pattern has infinitely many prime starts. -/
theorem infinite_tuples_of_hardy_littlewood_conjecture (T : Finset Nat)
    (hconst : 0 < hardy_littlewood_constant T) (h : hardy_littlewood_conjecture T) :
    {n : ℕ | ∀ t ∈ T, (n + t).Prime}.Infinite :=
  -- The actual count grows like the prediction, which grows without bound,
  -- and it counts prime starts only.
  infinite_of_tendsto_count (actual_tuple_count T)
    (fun _ => ⟨_, rfl, fun _ hn => (Finset.mem_filter.mp hn).2⟩)
    (h.tendsto_atTop_iff.mpr (tendsto_hardy_littlewood_main_term_atTop T hconst))

/-- The claim `infinite_twin_primes_of_hardy_littlewood_conjecture`.

**Step:** positivity of the constant and admissibility of {0, 2} imply that
the Hardy–Littlewood conjecture for the twin pattern would give infinitely
many twin primes. It is the case {0, 2} of
`infinite_tuples_of_hardy_littlewood_conjecture`. -/
theorem infinite_twin_primes_of_hardy_littlewood_conjecture_step
    (h_pos : RNS.SingularSeries.hardy_littlewood_constant_pos)
    (h_adm : RNS.Admissibility.zero_two_admissible) :
    infinite_twin_primes_of_hardy_littlewood_conjecture := by
  intro h
  -- Every start of the twin pattern is a twin prime.
  refine Set.Infinite.mono (fun n hn => ?_)
    (infinite_tuples_of_hardy_littlewood_conjecture ({0, 2} : Finset Nat)
      (h_pos _ h_adm (by decide)) h)
  exact ⟨by simpa using hn 0 (by simp), hn 2 (by simp)⟩

end RNS.HardyLittlewood

#print axioms RNS.HardyLittlewood.infinite_twin_primes_of_hardy_littlewood_conjecture_step
