/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunTwinCount.Conclusions
import RNSNetwork.Nodes.PatternUpperBound.Conclusions
import RNSSolutions.Shared.SurvivorFacts
import RNSSolutions.Shared.PatternFacts
import Mathlib.Tactic.Linarith

/-!
# Proofs for BrunTwinCount

Imports claims only, never other nodes' proofs.

* `shift_multiples_count` is a step from `PatternUpperBound.pattern_multiples_count`, the same
  count for any set of linear forms: here the forms are `m` and `m + c`. A prime wheel blocks one
  position (the residue 0) when it divides `c`, and two (0 and minus `c`) otherwise, which is
  `shift_rho`. At `c = 0` the two forms are one form, `m`; for prime wheels the product divides
  `m · m` exactly when it divides `m`, and every wheel blocks one position.
The count is kept as a claim because `SelbergTwinRails` and `BrunTwinBound` use it with the
explicit root count `shift_rho` rather than the blocked counts of a set of forms.
-/

namespace RNS.BrunTwinCount

open RNS.PatternUpperBound RNS.BadWheels RNS.PatternFacts

/-! ### The counts -/

/-- The claim `shift_multiples_count`, from `PatternUpperBound.pattern_multiples_count` with the
forms `m` and `m + c`. -/
theorem shift_multiples_count_step (h : pattern_multiples_count) : shift_multiples_count := by
  intro D c N hD
  rcases Nat.eq_zero_or_pos c with rfl | hc
  -- c = 0: the one form m; the product of prime wheels divides m · m exactly when it divides m.
  · have hrho : shift_rho 0 D = pattern_rho {(1, 0)} D := by
      unfold shift_rho pattern_rho
      exact Finset.prod_congr rfl fun p hp => by
        rw [if_pos (dvd_zero p), blocked_count_zero p (hD p hp).pos]
    have hfilt : (Finset.Ioc 0 N).filter (fun m => D.prod id ∣ m * (m + 0)) =
        (Finset.Ioc 0 N).filter (fun m => D.prod id ∣ pattern_value {(1, 0)} m) :=
      Finset.filter_congr fun m _ => by
        rw [pattern_value_zero, RNS.SurvivorFacts.prod_dvd_iff hD,
          RNS.SurvivorFacts.prod_dvd_iff hD]
        exact forall₂_congr fun q hq => by rw [add_zero, (hD q hq).dvd_mul, or_self]
    rw [hfilt, hrho]
    exact h {(1, 0)} D N hD
  -- c ≠ 0: the two forms m and m + c.
  · have hrho : shift_rho c D = pattern_rho {(1, 0), (1, c)} D := by
      unfold shift_rho pattern_rho
      exact Finset.prod_congr rfl fun p hp =>
        (blocked_count_shift p c (hD p hp).pos hc.ne').symm
    have hfilt : (Finset.Ioc 0 N).filter (fun m => D.prod id ∣ m * (m + c)) =
        (Finset.Ioc 0 N).filter (fun m => D.prod id ∣ pattern_value {(1, 0), (1, c)} m) :=
      Finset.filter_congr fun m _ => by rw [pattern_value_shift c m hc.ne']
    rw [hfilt, hrho]
    exact h {(1, 0), (1, c)} D N hD

end RNS.BrunTwinCount

#print axioms RNS.BrunTwinCount.shift_multiples_count_step
