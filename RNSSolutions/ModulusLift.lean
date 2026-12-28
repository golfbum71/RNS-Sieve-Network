/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.ModulusLift.Conclusions
import Mathlib.Tactic

/-!
# Proofs for ModulusLift

Built clean by `lake build RNSSolutions` on 2026-11-23; `#print axioms` shows only
`propext`, `Classical.choice`, `Quot.sound`.

The remainder of `c * y` for `c * d` is `c` times the remainder of `y` for `d`,
so both distances from the start scale by `c`. A good time `t / d` is the time
`(t * e) / (d * e)`. Remainders: `(r % d) * t` and `r * t` leave the same
remainder for `d`. A common factor of a number and `d` divides every multiple of
`d`, hence divides the number's greatest common factor with that multiple.
-/

namespace RNS.ModulusLift

open RNS.PileUpLock

/-- The claim `far_scale`: scaling the lap and the position together does not change whether the
position is far from the start. -/
theorem far_scale_holds : far_scale := by
  -- Take the number of runners, the parts, the scale factor `c` (positive) and the position.
  intro n d c y hc
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  -- "Far" is two inequalities about the position's remainder.
  unfold far
  -- The remainder of c × y on division by c × d is c times the remainder of y on division by d.
  have hmod : ((c : ℤ) * y) % ((c * d : ℕ) : ℤ) = (c : ℤ) * (y % (d : ℤ)) := by
    push_cast
    exact Int.mul_emod_mul_of_pos _ _ hc'
  rw [hmod]
  push_cast
  -- Call the remainder of y `r`.
  set r := y % (d : ℤ)
  -- Both sides of each inequality pick up a factor of c.
  have e1 : (n : ℤ) * ((c : ℤ) * r) = (c : ℤ) * ((n : ℤ) * r) := by ring
  have e2 : (n : ℤ) * ((c : ℤ) * (d : ℤ) - (c : ℤ) * r) = (c : ℤ) * ((n : ℤ) * ((d : ℤ) - r)) := by
    ring
  rw [e1, e2]
  -- Two directions.
  constructor
  -- Divide both inequalities by the positive c ...
  · rintro ⟨h1, h2⟩
    exact ⟨le_of_mul_le_mul_left h1 hc', le_of_mul_le_mul_left h2 hc'⟩
  -- ... or multiply them by c.
  · rintro ⟨h1, h2⟩
    exact ⟨mul_le_mul_of_nonneg_left h1 hc'.le, mul_le_mul_of_nonneg_left h2 hc'.le⟩

/-- The claim `good_lifts`, from `far_scale`. -/
theorem good_lifts_step (h : far_scale) : good_lifts := by
  -- A good time at `d` parts is some step `t` that puts every runner far away.
  intro n d d' R hd' hdd ⟨t, ht⟩
  -- Write the multiple as d × e.
  obtain ⟨e, rfl⟩ := hdd
  -- e is positive.
  have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hd')
  -- Use the step t × e at d × e parts.
  refine ⟨t * e, fun r hr => ?_⟩
  -- By `far_scale`, each runner is far at d × e parts exactly when it was far at d parts.
  have key := (h n d e (r * t) he).mpr (ht r hr)
  rw [show d * e = e * d by ring]
  rw [show r * (t * (e : ℤ)) = (e : ℤ) * (r * t) by ring]
  exact key

/-- The claim `good_lifts`, proved outright by plugging in `far_scale`. -/
theorem good_lifts_holds : good_lifts := good_lifts_step far_scale_holds

/-- The claim `good_residues`: only the remainders of the speeds matter. -/
theorem good_residues_holds : good_residues := by
  intro n d R
  -- Replacing a speed by its remainder does not change whether the runner is far:
  have key : ∀ (r t : ℤ), far n d ((r % (d : ℤ)) * t) ↔ far n d (r * t) := by
    intro r t
    -- the position (remainder × t) has the same remainder as (speed × t).
    have hy : ((r % (d : ℤ)) * t) % (d : ℤ) = (r * t) % (d : ℤ) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    unfold far
    rw [hy]
  -- Two directions, each moving a good time across using that fact.
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, fun r hr => (key r t).mp (ht _ (Multiset.mem_map_of_mem _ hr))⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, fun r hr => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hr
    exact (key a t).mpr (ht a ha)

/-- The claim `bad_lists_lift`, from `good_lifts` and `good_residues`. -/
theorem bad_lists_lift_step (hL : good_lifts) (hR : good_residues) : bad_lists_lift := by
  intro n d d' R hd' hdd hgood
  -- Replace the remainders by the speeds themselves (only remainders matter),
  rw [hR n d R] at hgood
  rw [hR n d' R]
  -- then lift from the cycle to its multiple.
  exact hL n d d' R hd' hdd hgood

/-- The claim `bad_lists_lift`, proved outright by plugging in the two claims above. -/
theorem bad_lists_lift_holds : bad_lists_lift :=
  bad_lists_lift_step good_lifts_holds good_residues_holds

/-- The claim `proper_lifts`. -/
theorem proper_lifts_holds : proper_lifts := by
  -- Suppose the number shares a factor with the cycle but not with the multiple.
  intro A d d' hdd hne hone
  apply hne
  -- Their common factor divides the number ...
  have h1 : ((Int.gcd A d : ℕ) : ℤ) ∣ A := Int.gcd_dvd_left A d
  -- ... and divides the multiple, since the cycle divides it.
  have h2 : ((Int.gcd A d : ℕ) : ℤ) ∣ (d' : ℤ) :=
    dvd_trans (Int.gcd_dvd_right A d) (Int.natCast_dvd_natCast.mpr hdd)
  -- So it divides the number's common factor with the multiple, which is 1,
  have h3 : Int.gcd A d ∣ Int.gcd A d' := Int.dvd_gcd h1 h2
  rw [hone] at h3
  -- so it is 1, contradicting "shares a factor".
  exact Nat.dvd_one.mp h3

end RNS.ModulusLift

#print axioms RNS.ModulusLift.far_scale_holds
#print axioms RNS.ModulusLift.good_lifts_holds
#print axioms RNS.ModulusLift.good_residues_holds
#print axioms RNS.ModulusLift.bad_lists_lift_holds
#print axioms RNS.ModulusLift.proper_lifts_holds
