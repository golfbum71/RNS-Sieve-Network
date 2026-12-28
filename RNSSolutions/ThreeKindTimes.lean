/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.ThreeKindTimes.Conclusions
import Mathlib.Tactic

/-!
# Proofs for ThreeKindTimes

Draft (2026-12-28).

Two members at the same place as a chosen member are at the same place as each
other (the difference of two multiples is a multiple). The team rule is
PileUpLock's pack rule with speeds measured from the chosen speed. The two steps
forget which kind of time was found.
-/

namespace RNS.ThreeKindTimes

open RNS.PileUpLock

theorem team_together_iff_reference_holds : team_together_iff_reference := by
  intro T a m k ha
  constructor
  · intro h b hb
    exact h b hb a ha
  · intro h x hx y hy
    have hxy := dvd_sub (h x hx) (h y hy)
    rw [show (x - y) * k = (x - a) * k - (y - a) * k by ring]
    exact hxy

theorem team_together_iff_step (h : RNS.PileUpLock.pack_together_iff) : team_together_iff := by
  intro T a m k
  exact h ℤ T (fun b => b - a) m k

theorem three_kinds_cover_step_holds : three_kinds_cover_step := by
  intro c h S h0 hc
  obtain ⟨m, k, hl, _⟩ := h S h0 hc
  exact ⟨m, k, hl⟩

theorem prime_times_step_holds : prime_times_step := by
  intro c h S h0 hc hp
  obtain ⟨p, k, _, hl⟩ := h S h0 hc hp
  exact ⟨p, k, hl⟩

/-- **Check** (team together away from the start): speeds 1 and 3 at time 1/2 are both
half a lap round, so the team is together; a definition that asked the team to be at the
start (PileUpLock's pack) would say no. -/
theorem check_team_together_off_start : team_together {1, 3} 2 1 := by
  unfold team_together; decide

/-- **Check**: speeds 1 and 2 at time 1/2 are at different places. -/
theorem check_team_apart : ¬ team_together {1, 2} 2 1 := by
  unfold team_together; decide

/-- **Check** (field-size kind): speeds 1, 2, 3 (a field of four runners with the target)
are lonely at time 1/4, a time of the field-size kind; a definition that took the
field size to be the number of moving runners would use the denominator 3, which is not
lonely here. -/
theorem check_field_size_kind : kind_time {1, 2, 3} 4 1 :=
  ⟨by unfold lonely_at far; decide, Or.inr (Or.inr (by decide))⟩

/-- **Check**: speeds 1, 2, 3 are not lonely at time 1/3. -/
theorem check_not_lonely_third : ¬ lonely_at {1, 2, 3} 3 1 := by
  unfold lonely_at far; decide

end RNS.ThreeKindTimes

#print axioms RNS.ThreeKindTimes.team_together_iff_reference_holds
#print axioms RNS.ThreeKindTimes.team_together_iff_step
#print axioms RNS.ThreeKindTimes.three_kinds_cover_step_holds
#print axioms RNS.ThreeKindTimes.prime_times_step_holds
