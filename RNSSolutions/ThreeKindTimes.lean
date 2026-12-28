/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.ThreeKindTimes.Conclusions
import RNSNetwork.Nodes.ModulusLift.Conclusions
import Mathlib.Tactic

/-!
# Proofs for ThreeKindTimes

Built clean, standard axioms only (GitHub Actions, 2026-12-28).

Two members at the same place as a chosen member are at the same place as each
other (the difference of two multiples is a multiple). The team rule is
PileUpLock's pack rule with speeds measured from the chosen speed. A set whose speeds share a factor is
reduced to one with none by dividing it out (ModulusLift's stretching rule carries
the lonely moment back). The two steps then forget which kind of time was found.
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

/-- The common factor of a nonempty set of nonzero speeds is not zero. -/
theorem common_factor_pos (S : Finset ℤ) (h0 : (0 : ℤ) ∉ S) (hne : S.Nonempty) :
    0 < (S.gcd id).natAbs := by
  rcases Nat.eq_zero_or_pos (S.gcd id).natAbs with h | h
  · exfalso
    obtain ⟨v, hv⟩ := hne
    have hg0 : S.gcd id = 0 := Int.natAbs_eq_zero.mp h
    have hd : S.gcd id ∣ id v := Finset.gcd_dvd hv
    rw [hg0] at hd
    have hv0 : v = 0 := zero_dvd_iff.mp hd
    exact h0 (hv0 ▸ hv)
  · exact h

/-- Dividing out the common factor: a nonempty set of nonzero speeds has a set of
the same size, with no common factor, whose lonely moments give lonely moments of
the original set (the lap cut into the common factor times as many parts). -/
theorem reduce_common_factor (hs : RNS.ModulusLift.far_scale) (S : Finset ℤ)
    (h0 : (0 : ℤ) ∉ S) (hne : S.Nonempty) :
    ∃ S' : Finset ℤ, (0 : ℤ) ∉ S' ∧ S'.card = S.card ∧ no_common_factor S' ∧
      (has_lonely_time S' → has_lonely_time S) := by
  classical
  -- The common factor `g` of the speeds, and its size `e`.
  set g : ℤ := S.gcd id with hg
  set e : ℕ := g.natAbs with he
  have hgd : ∀ v ∈ S, g ∣ v := fun v hv => Finset.gcd_dvd hv
  have hed : ∀ v ∈ S, (e : ℤ) ∣ v := fun v hv => Int.natAbs_dvd.mpr (hgd v hv)
  have he0 : 0 < e := common_factor_pos S h0 hne
  have heq : ∀ v ∈ S, (e : ℤ) * (v / e) = v := fun v hv => Int.mul_ediv_cancel' (hed v hv)
  -- Dividing by the common factor keeps the speeds apart.
  have hcard : (S.image (fun v => v / (e : ℤ))).card = S.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have hab' : a / (e : ℤ) = b / e := hab
    calc a = (e : ℤ) * (a / e) := (heq a ha).symm
      _ = (e : ℤ) * (b / e) := by rw [hab']
      _ = b := heq b hb
  refine ⟨S.image (fun v => v / (e : ℤ)), ?_, hcard, ?_, ?_⟩
  · -- No reduced speed is zero.
    intro hm
    obtain ⟨v, hv, hv0⟩ := Finset.mem_image.mp hm
    apply h0
    have h1 := heq v hv
    rw [hv0, mul_zero] at h1
    exact h1 ▸ hv
  · -- A factor of every reduced speed, times `e`, divides every speed, hence `g`, hence `e`.
    intro q hq
    have hdg : (e : ℤ) * q ∣ g := by
      apply Finset.dvd_gcd
      intro v hv
      have h3 := mul_dvd_mul_left (e : ℤ) (hq (v / e) (Finset.mem_image_of_mem _ hv))
      rw [heq v hv] at h3
      exact h3
    have hge : g ∣ (e : ℤ) := Int.dvd_natAbs.mpr (dvd_refl g)
    have hee : (e : ℤ) * q ∣ (e : ℤ) * 1 := by
      rw [mul_one]
      exact dvd_trans hdg hge
    have hne0 : (e : ℤ) ≠ 0 := by exact_mod_cast he0.ne'
    exact (mul_dvd_mul_iff_left hne0).mp hee
  · -- A lonely moment `k / m` of the reduced speeds is the lonely moment `k / (e m)` of the speeds.
    rintro ⟨m, k, hmk⟩
    unfold lonely_at at hmk
    obtain ⟨hm, hl⟩ := hmk
    refine ⟨e * m, k, ?_⟩
    unfold lonely_at
    refine ⟨Nat.mul_pos he0 hm, ?_⟩
    intro v hv
    have h4 := hl (v / e) (Finset.mem_image_of_mem _ hv)
    rw [hcard] at h4
    have h5 := (hs (S.card + 1) m e ((v / e) * k) he0).mpr h4
    rwa [← mul_assoc, heq v hv] at h5

/-- The empty set of speeds is lonely at once. -/
theorem empty_lonely : has_lonely_time (∅ : Finset ℤ) := by
  refine ⟨1, 0, ?_⟩
  unfold lonely_at
  exact ⟨Nat.one_pos, fun v hv => absurd hv (Finset.notMem_empty v)⟩

theorem common_factor_reduction_step (hs : RNS.ModulusLift.far_scale) :
    common_factor_reduction := by
  intro c h S h0 hc
  rcases S.eq_empty_or_nonempty with hS | hne
  · rw [hS]
    exact empty_lonely
  · obtain ⟨S', h0', hcard, hnc, hlift⟩ := reduce_common_factor hs S h0 hne
    exact hlift (h S' h0' (by rw [hcard]; exact hc) hnc)

theorem three_kinds_cover_step_holds_from (hs : RNS.ModulusLift.far_scale) :
    three_kinds_cover_step := by
  intro c h
  apply common_factor_reduction_step hs c
  intro S h0 hc hnc
  obtain ⟨m, k, hl, _⟩ := h S h0 hc hnc
  exact ⟨m, k, hl⟩

theorem prime_times_step_holds_from (hs : RNS.ModulusLift.far_scale) : prime_times_step := by
  intro c h S h0 hc hp
  rcases S.eq_empty_or_nonempty with hS | hne
  · rw [hS]
    exact empty_lonely
  · obtain ⟨S', h0', hcard, hnc, hlift⟩ := reduce_common_factor hs S h0 hne
    apply hlift
    obtain ⟨p, k, _, hl⟩ := h S' h0' (by rw [hcard]; exact hc) (by rw [hcard]; exact hp) hnc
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
#print axioms RNS.ThreeKindTimes.common_factor_reduction_step
#print axioms RNS.ThreeKindTimes.three_kinds_cover_step_holds_from
#print axioms RNS.ThreeKindTimes.prime_times_step_holds_from
