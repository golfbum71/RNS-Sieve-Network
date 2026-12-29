/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.TeamShift.Conclusions
import RNSNetwork.Nodes.ModulusLift.Conclusions
import RNSSolutions.Shared.GcdFacts
import Mathlib.Tactic

/-!
# Proofs for TeamShift

Take the team's lonely time `k₀ / m₀` and the new denominator `|q| * m₀`. The
numerator `k₀ * |q| + j * m₀` keeps every team runner in the same place on the
track (ModulusLift's `far_scale`, taken as a named hypothesis). For the extra
runner, Bézout's identity for `u` and `q` reaches every spot `x + c * s`
(`x = u * k₀ * |q|`, `s = gcd(u, q) * m₀`), and these spots are evenly spaced,
at least two of them round the lap (`spaced_quarter`); the first one past a
quarter of a lap is also short of three quarters.
-/

namespace RNS.TeamShift

open RNS.LonelyRunner

/-- **Step.**

Evenly spaced spots, at least two to a lap of length `E * s`, starting below
the spacing `s`: one of them lies between a quarter and three quarters of the lap. -/
theorem spaced_quarter (p0 s E : ℤ) (hs : 0 < s) (h0 : 0 ≤ p0) (h1 : p0 < s) (hE : 2 ≤ E) :
    ∃ c : ℕ, 0 ≤ p0 + c * s ∧ p0 + c * s < E * s ∧ E * s ≤ 4 * (p0 + c * s) ∧
      E * s ≤ 4 * (E * s - (p0 + c * s)) := by
  classical
  -- The lap is at least two spacings long.
  have hEs : 2 * s ≤ E * s := by nlinarith
  -- Some spot reaches a quarter of the lap (take enough spacings).
  have hex : ∃ c : ℕ, E * s ≤ 4 * (p0 + (c : ℤ) * s) := by
    refine ⟨E.toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    nlinarith
  -- Take the first such spot c.
  obtain ⟨c, hc, hmin⟩ : ∃ c : ℕ, E * s ≤ 4 * (p0 + (c : ℤ) * s) ∧
      ∀ c' : ℕ, c' < c → ¬ E * s ≤ 4 * (p0 + (c' : ℤ) * s) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun c' h => Nat.find_min hex h⟩
  -- Use it.
  refine ⟨c, ?_⟩
  -- Two cases.
  cases c with
  -- If it is the very first spot (c = 0), it is below one spacing, hence below three quarters of
  -- the lap.
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hc ⊢
    refine ⟨h0, by linarith, hc, by linarith⟩
  -- Otherwise the spot before it was below a quarter of the lap,
  | succ c' =>
    have hlt := not_le.mp (hmin c' (Nat.lt_succ_self c'))
    -- and this spot is one spacing further on,
    have e : ((c' + 1 : ℕ) : ℤ) * s = (c' : ℤ) * s + s := by push_cast; ring
    rw [e] at hc ⊢
    -- so it lies between a quarter and three quarters of the lap.
    have hc's : 0 ≤ (c' : ℤ) * s := mul_nonneg (by positivity) hs.le
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Routine.** Going round whole laps does not change whether a point is far from the start. -/
private theorem far_add_mul (n m : ℕ) (y t : ℤ) : far n m (y + (m : ℤ) * t) ↔ far n m y := by
  unfold far
  rw [Int.add_mul_emod_self_left]

/-- **Routine.** Far enough for `n` runners is far enough for more. -/
private theorem far_mono {n n' m : ℕ} {y : ℤ} (hm : 0 < m) (hn : n ≤ n') (h : far n m y) :
    far n' m y := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (n : ℤ) ≤ n' := by exact_mod_cast hn
  -- The remainder is between 0 and m, so a larger n only helps.
  have h0 := Int.emod_nonneg y hm'.ne'
  have h1 := Int.emod_lt_of_pos y hm'
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hn' h0),
    h.2.trans (mul_le_mul_of_nonneg_right hn' (by linarith))⟩

/-- **Key.** The extra runner reaches a good spot: if `q` does not divide its speed `u`, then
shifting the clock by some number `j` of steps of `1 / |q|` puts it at least a quarter of a lap from
the start. -/
private theorem extra_runner_far {u q : ℤ} (k0 : ℤ) {m0 : ℕ} (hq0 : q ≠ 0) (hqu : ¬ q ∣ u)
    (hm0 : 0 < m0) :
    ∃ j : ℤ, far 4 (q.natAbs * m0) (u * (k0 * (q.natAbs : ℤ) + j * m0)) := by
  have hm0' : (0 : ℤ) < m0 := by exact_mod_cast hm0
  -- |q| = D × E with E at least 2, and a multiplier A reaches every multiple of D (Bézout).
  obtain ⟨D, E, A, hDpos, hE2, habs, hA⟩ := GcdFacts.gcd_split_of_not_dvd hq0 hqu
  -- The spots are s = D × m0 apart; x is the runner's position at the old time, scaled by |q|.
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = D * m0 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = u * k0 * |q| := ⟨_, rfl⟩
  have hspos : 0 < s := by
    rw [hs]
    exact mul_pos hDpos hm0'
  -- Pick the spot c1 between a quarter and three quarters of the lap (lemma above).
  obtain ⟨c1, hP0, hP1, hP2, hP3⟩ := spaced_quarter (x % s) s E hspos
    (Int.emod_nonneg x hspos.ne') (Int.emod_lt_of_pos x hspos) hE2
  -- Shift by A × (c1 − x divided by s) steps.
  obtain ⟨t, ht⟩ := hA ((c1 : ℤ) - x / s)
  have hxdiv := Int.emod_add_ediv_mul x s
  have hM : ((q.natAbs * m0 : ℕ) : ℤ) = E * s := by
    rw [Nat.cast_mul, Int.natCast_natAbs, habs, hs]
    ring
  refine ⟨A * ((c1 : ℤ) - x / s), ?_⟩
  -- The new position is that spot, plus whole laps.
  have hsplit : u * (k0 * (q.natAbs : ℤ) + A * ((c1 : ℤ) - x / s) * m0)
      = (x % s + (c1 : ℤ) * s) + ((q.natAbs * m0 : ℕ) : ℤ) * t := by
    rw [Nat.cast_mul, Int.natCast_natAbs]
    linear_combination (m0 : ℤ) * ht - hx - hxdiv - ((c1 : ℤ) - x / s) * hs
  rw [hsplit, far_add_mul]
  unfold far
  rw [hM, Int.emod_eq_of_lt hP0 hP1]
  push_cast
  exact ⟨hP2, hP3⟩

/-- The claim `team_shift`, from ModulusLift's `far_scale` (stretching the lap) as a named
hypothesis. Roadmap: keep the team's lonely time and cut the lap into |q| times as many parts. Every
team member stays where it was, whatever whole number of steps of 1/|q| the clock is shifted by,
since q divides its speed; and some shift brings the extra runner at least a quarter of a lap from
the start. -/
theorem team_shift_holds_from (hs : RNS.ModulusLift.far_scale) : team_shift := by
  -- Take the team T, the extra speed u, the shared factor q, and the team's lonely time
  -- (denominator m0, numerator k0).
  intro T u q hcard hq hqu hT
  obtain ⟨m0, k0, hm0, hfar⟩ := hT
  -- The extra runner is not on the team, since q does not divide its speed.
  have hu : u ∉ T := fun h => hqu (hq u h)
  -- q is not 0: the team has two different speeds.
  have hq0 : q ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    exact hab ((zero_dvd_iff.mp (hq a ha)).trans (zero_dvd_iff.mp (hq b hb)).symm)
  have hQ : 0 < q.natAbs := Int.natAbs_pos.mpr hq0
  have hM : 0 < q.natAbs * m0 := Nat.mul_pos hQ hm0
  -- The shift j that suits the extra runner (lemma above).
  obtain ⟨j, hj⟩ := extra_runner_far k0 hq0 hqu hm0
  refine ⟨q.natAbs * m0, k0 * (q.natAbs : ℤ) + j * m0, hM, ?_⟩
  have hn : (insert u T).card + 1 = T.card + 2 := by
    rw [Finset.card_insert_of_notMem hu]
  -- Check every runner.
  intro v hv
  rcases Finset.mem_insert.mp hv with heq | hvT
  -- The extra runner is a quarter of a lap away, enough for four runners or more.
  · rw [hn, heq]
    exact far_mono hM (by omega) hj
  -- A team runner has speed |q| × w, so its new position is |q| × (old position) plus whole laps:
  · obtain ⟨w, hw⟩ : (q.natAbs : ℤ) ∣ v := Int.natAbs_dvd.mpr (hq v hvT)
    have hpos : v * (k0 * (q.natAbs : ℤ) + j * m0)
        = (q.natAbs : ℤ) * (v * k0) + ((q.natAbs * m0 : ℕ) : ℤ) * (w * j) := by
      rw [Nat.cast_mul]
      linear_combination (j * m0) * hw
    -- the same place on the track as before, by the stretching rule.
    have hold := (hs (T.card + 1) m0 q.natAbs (v * k0) hQ).mpr (hfar v hvT)
    rw [hn, hpos, far_add_mul]
    exact far_mono hM (by omega) hold

/-- The claim `team_shift_step`, from `team_shift`: the conjecture for fewer runners gives the team
its lonely time. -/
theorem team_shift_step_holds_from (h : team_shift) : team_shift_step := by
  intro c hc T u q h0 hcard hcardc hq hqu
  exact h T u q hcard hq hqu (hc T h0 hcardc)

end RNS.TeamShift

#print axioms RNS.TeamShift.team_shift_holds_from
#print axioms RNS.TeamShift.team_shift_step_holds_from
