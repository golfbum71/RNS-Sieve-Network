/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.TeamShift.Conclusions
import Mathlib.Tactic

/-!
# Proofs for TeamShift

Built clean by `lake build RNSSolutions` on 2026-11-23; `#print axioms` shows only
`propext`, `Classical.choice`, `Quot.sound`.

Take the team's lonely time `k₀ / m₀` and the new denominator `|q| * m₀`. The
numerator `k₀ * |q| + j * m₀` keeps every team runner at `|q|` times its old
remainder, so its distance from the start in laps is unchanged. For the extra
runner, Bézout's identity for `u` and `q` reaches every spot `x + c * s`
(`x = u * k₀ * |q|`, `s = gcd(u, q) * m₀`), and these spots are evenly spaced,
at least two of them round the lap (`spaced_quarter`); the first one past a
quarter of a lap is also short of three quarters.
-/

namespace RNS.TeamShift

open RNS.PileUpLock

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

/-- **Step.** A team runner keeps its distance: if its speed v is |q| w and it was far at
time k0/m0 with n0 + 1 runners, then at the time (k0 |q| + j m0)/(|q| m0) it is |q| times as far
round a lap |q| times as long, which is far enough with one more runner. -/
private theorem team_runner_far {q v w k0 j n0 : ℤ} {m0 : ℕ} (hQ : 0 < |q|) (hm0' : (0 : ℤ) < m0)
    (hw : v = |q| * w) (hA : (m0 : ℤ) ≤ (n0 + 1) * (v * k0 % (m0 : ℤ)))
    (hB : (m0 : ℤ) ≤ (n0 + 1) * ((m0 : ℤ) - v * k0 % (m0 : ℤ))) :
    |q| * (m0 : ℤ) ≤ (n0 + 2) * (v * (k0 * |q| + j * m0) % (|q| * (m0 : ℤ))) ∧
      |q| * (m0 : ℤ) ≤ (n0 + 2) * (|q| * (m0 : ℤ) - v * (k0 * |q| + j * m0) % (|q| * (m0 : ℤ))) := by
  set M : ℤ := |q| * (m0 : ℤ) with hM
  -- Its new position is |q| × (old position) plus a multiple of M,
  have hsplit : v * (k0 * |q| + j * m0) = |q| * (v * k0) + M * (w * j) := by
    rw [hM]
    calc v * (k0 * |q| + j * m0) = |q| * (v * k0) + v * j * m0 := by ring
      _ = |q| * (v * k0) + |q| * w * j * m0 := by rw [hw]
      _ = |q| * (v * k0) + |q| * (m0 : ℤ) * (w * j) := by ring
  -- so its remainder on M is |q| times its old remainder.
  have hmod : (v * (k0 * |q| + j * m0)) % M = |q| * ((v * k0) % m0) := by
    rw [hsplit, Int.add_mul_emod_self_left, hM, Int.mul_emod_mul_of_pos _ _ hQ]
  rw [hmod, hM]
  -- The old remainder is between 0 and m0.
  have hr0 : 0 ≤ (v * k0) % (m0 : ℤ) := Int.emod_nonneg _ (ne_of_gt hm0')
  have hr1 : (v * k0) % (m0 : ℤ) < m0 := Int.emod_lt_of_pos _ hm0'
  have hr2 : (0 : ℤ) ≤ (m0 : ℤ) - (v * k0) % (m0 : ℤ) := by linarith
  set r : ℤ := (v * k0) % (m0 : ℤ) with hr
  -- With one more runner the "far" bound only needs to be slightly stronger, and scaling by |q|
  -- keeps the old margins.
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hA hQ.le
    have h2 := mul_nonneg hQ.le hr0
    have e : (n0 + 2) * (|q| * r) = |q| * ((n0 + 1) * r) + |q| * r := by
      ring
    rw [e]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hB hQ.le
    have h2 := mul_nonneg hQ.le hr2
    have e : (n0 + 2) * (|q| * (m0 : ℤ) - |q| * r) =
        |q| * ((n0 + 1) * ((m0 : ℤ) - r)) + |q| * ((m0 : ℤ) - r) := by
      ring
    rw [e]
    linarith

/-- The claim `team_shift`. Roadmap: keep the team's lonely time and slow it down by a factor |q|,
so every team member's position is scaled but stays far from the start (q divides each team speed);
the extra runner's possible positions at the scaled times are spaced D m0 apart (D the common
factor of u and q), and Bézout picks one between a quarter and three quarters of the lap. -/
theorem team_shift_holds : team_shift := by
  -- Take the team T, the extra speed u, the shared factor q, and the team's lonely time
  -- (denominator m0, numerator k0).
  intro T u q hcard hu hq hqu hT
  obtain ⟨m0, k0, hm0, hfar⟩ := hT
  -- q is not 0: the team has two different speeds
  have hq0 : q ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have h1 := hq a ha
    have h2 := hq b hb
    rw [zero_dvd_iff] at h1 h2
    exact hab (h1.trans h2.symm)
  -- |q| is positive,
  have hQ : 0 < |q| := abs_pos.mpr hq0
  -- and so is m0.
  have hm0' : (0 : ℤ) < m0 := by exact_mod_cast hm0
  -- the greatest common factor of u and q, and the number of spots
  -- Let D be the greatest common factor of u and q.
  set D : ℤ := (Int.gcd u q : ℤ) with hD
  -- D divides u; write q = D × e.
  have hDu : D ∣ u := Int.gcd_dvd_left u q
  obtain ⟨e, he⟩ : D ∣ q := Int.gcd_dvd_right u q
  -- D is not 0 (q is not 0),
  have hDnn : 0 ≤ D := by rw [hD]; positivity
  have hD0 : D ≠ 0 := by
    rintro h
    rw [h, zero_mul] at he
    exact hq0 he
  -- so D is positive.
  have hDpos : 0 < D := lt_of_le_of_ne hDnn (Ne.symm hD0)
  -- e is not 0.
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at he
    exact hq0 he
  -- Let E = |e|; it is at least 2,
  set E : ℤ := |e| with hE
  have hE2 : 2 ≤ E := by
    have h0 : 0 < |e| := abs_pos.mpr he0
    -- since E = 1 would make q = ±D divide u.
    by_contra hlt
    have hE_eq : |e| = 1 := by omega
    apply hqu
    rcases (abs_eq zero_le_one).mp hE_eq with h | h
    · rw [he, h, mul_one]; exact hDu
    · rw [he, h, mul_neg_one]; exact neg_dvd.mpr hDu
  -- |q| = D × E.
  have habs : |q| = D * E := by rw [he, abs_mul, abs_of_nonneg hDnn]
  -- q = |q| × σ for a sign σ.
  obtain ⟨σ, hσ⟩ := abs_dvd_self q
  -- Bézout: D = u A + q B.
  have hbez : D = u * Int.gcdA u q + q * Int.gcdB u q := Int.gcd_eq_gcd_ab u q
  -- the extra runner's spots
  -- The spacing s = D × m0 is positive.
  set s : ℤ := D * m0 with hs
  have hspos : 0 < s := mul_pos hDpos hm0'
  -- x is where the extra runner sits at the old time, scaled up by |q|.
  set x : ℤ := u * k0 * |q| with hx
  have hxdiv := Int.emod_add_ediv_mul x s
  -- Pick the spot c1 between a quarter and three quarters of the lap (lemma above).
  obtain ⟨c1, hP0, hP1, hP2, hP3⟩ := spaced_quarter (x % s) s E hspos
    (Int.emod_nonneg x (ne_of_gt hspos)) (Int.emod_lt_of_pos x hspos) hE2
  -- Shift the time by j = A × c spacings, with c = c1 − (x divided by s).
  set c : ℤ := (c1 : ℤ) - x / s with hc
  set j : ℤ := Int.gcdA u q * c with hj
  -- The new denominator M = |q| × m0, which equals E × s.
  set M : ℤ := |q| * (m0 : ℤ) with hM
  have hMs : M = E * s := by rw [hM, habs, hs]; ring
  have hMpos : 0 < M := mul_pos hQ hm0'
  -- The new time: denominator |q| m0, numerator k0 |q| + j m0.
  refine ⟨q.natAbs * m0, k0 * |q| + j * m0, Nat.mul_pos (Int.natAbs_pos.mpr hq0) hm0, ?_⟩
  -- Some casts and counts.
  have hcast : ((q.natAbs * m0 : ℕ) : ℤ) = M := by
    rw [hM, Nat.cast_mul, Int.natCast_natAbs]
  have hn : ((insert u T).card : ℤ) + 1 = (T.card : ℤ) + 2 := by
    rw [Finset.card_insert_of_notMem hu]; push_cast; ring
  have hT2 : (2 : ℤ) ≤ T.card := by exact_mod_cast hcard
  -- Check every runner.
  intro v hv
  unfold far
  rw [hcast]
  push_cast
  rw [hn]
  -- Two cases: the extra runner or a team runner.
  rcases Finset.mem_insert.mp hv with heq | hvT
  · -- the extra runner lands on the chosen spot
    rw [heq]
    -- The extra runner's position is (x mod s) + c1 × s, plus a multiple of M.
    have hsplit : u * (k0 * |q| + j * m0) =
        ((x % s) + (c1 : ℤ) * s) + M * (-(σ * Int.gcdB u q * c)) := by
      have hqσ : q = |q| * σ := hσ
      have key : u * j * m0 = c * s - c * q * Int.gcdB u q * m0 := by
        rw [hj, hs]
        calc u * (Int.gcdA u q * c) * m0
            = c * (u * Int.gcdA u q + q * Int.gcdB u q) * m0 - c * q * Int.gcdB u q * m0 := by ring
          _ = c * (D * m0) - c * q * Int.gcdB u q * m0 := by rw [← hbez]; ring
      calc u * (k0 * |q| + j * m0)
          = x + u * j * m0 := by rw [hx]; ring
        _ = x + (c * s - c * q * Int.gcdB u q * m0) := by rw [key]
        _ = (x % s + x / s * s) + ((c1 - x / s) * s - c * (|q| * σ) * Int.gcdB u q * m0) := by
            rw [hxdiv, ← hqσ, hc]
        _ = ((x % s) + (c1 : ℤ) * s) + M * (-(σ * Int.gcdB u q * c)) := by rw [hM]; ring
    -- So its remainder on M is exactly that spot,
    have hmod : (u * (k0 * |q| + j * m0)) % M = (x % s) + (c1 : ℤ) * s := by
      rw [hsplit, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt hP0 (by rw [hMs]; exact hP1)
    -- which lies between a quarter and three quarters of the lap,
    rw [hmod, hMs]
    have hT0 : (0 : ℤ) ≤ (T.card : ℤ) - 2 := by linarith
    -- so it is far enough from the start for any number of runners (at least 2 on the team).
    constructor
    · nlinarith [mul_nonneg hT0 hP0]
    · nlinarith [mul_nonneg hT0 (show (0 : ℤ) ≤ E * s - (x % s + (c1 : ℤ) * s) by linarith)]
  · -- a team runner keeps its distance, scaled by |q|
    -- A team runner's speed v is a multiple of |q|; write v = |q| w.
    obtain ⟨w, hw⟩ := (abs_dvd q v).mpr (hq v hvT)
    -- At the old time it was far.
    have hold := hfar v hvT
    unfold far at hold
    push_cast at hold
    exact team_runner_far hQ hm0' hw hold.1 hold.2


/-- The claim `team_shift_step`, from `team_shift`: the conjecture for fewer runners gives the team
its lonely time. -/
theorem team_shift_step_holds_from (h : team_shift) : team_shift_step := by
  intro c hc T u q h0 hcard hcardc hu hq hqu
  exact h T u q hcard hu hq hqu (hc T h0 hcardc)

/-- The claim `team_shift_step`, proved outright by plugging in the claim above. -/
theorem team_shift_step_holds : team_shift_step :=
  team_shift_step_holds_from team_shift_holds

end RNS.TeamShift

#print axioms RNS.TeamShift.team_shift_holds
#print axioms RNS.TeamShift.team_shift_step_holds
