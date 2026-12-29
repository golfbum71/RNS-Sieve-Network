/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.CRT.Conclusions
import RNSNetwork.Nodes.BlockingRuns.Conclusions
import RNSSolutions.Shared.WheelFacts
import RNSSolutions.Shared.SurvivorFacts

/-!
# Proofs for BlockingRuns

Imports claims only, never other nodes' proofs. `blocked_run_is_shift` is
proved as a step from `CRT`'s `crt_map_bijective`, taken as a named
hypothesis; `exists_blocked_run_iff_exists_survivor_gap_ge` is proved as a step from
`blocked_run_is_shift`. `RNSSolutions/Assemble.lean` joins them up.
-/

namespace RNS.BlockingRuns

open RNS.CRT

/-- **Routine.**

1 survives every wheel. -/
private theorem one_survives (limit : Nat) : ∀ q ∈ active_primes limit, ¬ q ∣ 1 :=
  fun _ hq => (WheelFacts.prime_of_mem_active_primes hq).not_dvd_one

/-- **Routine.** At or above any number there is a survivor: 1 plus that many cycles. -/
private theorem exists_survivor_ge (limit n : Nat) :
    ∃ m, n ≤ m ∧ ∀ q ∈ active_primes limit, ¬ q ∣ m := by
  have hP := WheelFacts.primorial_modulus_pos limit
  refine ⟨1 + primorial_modulus limit * n, ?_, by
    rw [Nat.mul_comm, WheelFacts.primorial_modulus_eq]
    exact (RNS.SurvivorFacts.survives_add_mul_prod _ 1 _).mpr (one_survives limit)⟩
  have : n ≤ primorial_modulus limit * n := Nat.le_mul_of_pos_left _ hP
  omega

/-- **Step.** A run of `L` blocked numbers starting at `s' ≥ 1` lies strictly between two
consecutive survivors at least `L + 1` apart: the last survivor before the run and the first one
after it (for an empty run, 1 and the next survivor). -/
private theorem survivor_gap_of_blocked_run (limit L s' : Nat) (hs'1 : 1 ≤ s')
    (hrun' : ∀ i < L, ∃ q ∈ active_primes limit, q ∣ s' + i) :
    ∃ a c : Nat, (∀ q ∈ active_primes limit, ¬ q ∣ a) ∧ (∀ q ∈ active_primes limit, ¬ q ∣ c) ∧
      a < c ∧ (∀ m, a < m → m < c → ∃ q ∈ active_primes limit, q ∣ m) ∧ L + 1 ≤ c - a := by
  classical
  -- Let P mean "survives every wheel".
  let P := fun n => ∀ q ∈ active_primes limit, ¬ q ∣ n
  by_cases hL : L = 0
  · -- No run to place: take 1 and the first survivor after it.
    subst hL
    have hex : ∃ m, 2 ≤ m ∧ P m := exists_survivor_ge limit 2
    -- Nothing between them survives.
    refine ⟨1, Nat.find hex, one_survives limit, (Nat.find_spec hex).2,
      by have := (Nat.find_spec hex).1; omega, fun m hm1 hm2 => ?_,
      by have := (Nat.find_spec hex).1; omega⟩
    by_contra hno
    push Not at hno
    exact absurd (Nat.find_min' hex ⟨by omega, hno⟩) (by omega)
  · -- The first number of the run is blocked, so s' is at least 2 (1 survives).
    have hs'2 : 2 ≤ s' := by
      by_contra h
      obtain ⟨q, hq, hd⟩ := hrun' 0 (by omega)
      rw [show s' = 1 by omega] at hd
      exact one_survives limit q hq (by simpa using hd)
    -- The first survivor at or after s' + L,
    have hex : ∃ m, s' + L ≤ m ∧ P m := exists_survivor_ge limit (s' + L)
    -- and the last survivor at or before s' − 1 (1 is one).
    have ha : P (Nat.findGreatest P (s' - 1)) :=
      Nat.findGreatest_spec (m := 1) (by omega) (one_survives limit)
    have hale : Nat.findGreatest P (s' - 1) ≤ s' - 1 := Nat.findGreatest_le _
    -- Their gap is at least L + 1.
    refine ⟨Nat.findGreatest P (s' - 1), Nat.find hex, ha, (Nat.find_spec hex).2,
      by have := (Nat.find_spec hex).1; omega, fun m hm1 hm2 => ?_,
      by have := (Nat.find_spec hex).1; omega⟩
    -- Nothing strictly between them survives:
    by_contra hno
    push Not at hno
    -- below s' it would contradict "last survivor before s'";
    by_cases h1 : m ≤ s' - 1
    · exact Nat.findGreatest_is_greatest hm1 h1 hno
    -- inside the run it is blocked;
    · by_cases h2 : m < s' + L
      · obtain ⟨q, hq, hd⟩ := hrun' (m - s') (by omega)
        rw [show s' + (m - s') = m by omega] at hd
        exact hno q hq hd
      -- after the run it would contradict "first survivor after".
      · exact absurd (Nat.find_min' hex ⟨by omega, hno⟩) (by omega)

/-- **Every setting of the wheels is a shift of the ordinary sieve**, as a step
from the Chinese Remainder Theorem. -/
theorem blocked_run_is_shift_step (hC : crt_map_bijective) : blocked_run_is_shift := by
  -- Take the wheels, a start s, a length L, a choice of blocked positions b, and a stretch they
  -- cover.
  intro limit s L b hrun
  -- The cycle length is not zero.
  have hP := (WheelFacts.primorial_modulus_pos limit).ne'
  have : NeZero (primorial_modulus limit) := ⟨hP⟩
  -- Chinese Remainder Theorem: some position x of the cycle sits at −b on every wheel.
  obtain ⟨x, hx⟩ := (hC limit).2 (fun q => - b q)
  -- That is, x (as a whole number) is at −b(q) on each wheel q.
  have hc : ∀ q : active_primes limit, ((x.val : Nat) : ZMod (q : Nat)) = - b q := by
    intro q
    have h := congrFun hx q
    simp only [crt_map, ZMod.castHom_apply, ZMod.cast_eq_val] at h
    exact h
  -- The shifted start is s + x + (one cycle), which is at least 1.
  refine ⟨s + x.val + primorial_modulus limit, by have := Nat.pos_of_ne_zero hP; omega,
    fun i hi => ?_⟩
  -- Take a position i in the stretch; some wheel q blocks s + i.
  obtain ⟨q, hq⟩ := hrun i hi
  -- That wheel divides the shifted number:
  refine ⟨q, q.2, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  -- the cycle is 0 on q,
  have hPq : ((primorial_modulus limit : Nat) : ZMod (q : Nat)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (WheelFacts.dvd_primorial_modulus q.2)
  -- and (s + i) + x + cycle sits at b(q) − b(q) + 0 = 0 on q.
  have e : s + x.val + primorial_modulus limit + i = (s + i) + x.val + primorial_modulus limit := by
    omega
  rw [e, Nat.cast_add, Nat.cast_add, hq, hc q, hPq, add_neg_cancel, add_zero]

/-- **Some setting blocks a run of length `L` exactly when some survivor gap is at least `L + 1`**,
as a step from `blocked_run_is_shift`. -/
theorem exists_blocked_run_iff_exists_survivor_gap_ge_step (hS : blocked_run_is_shift) :
    exists_blocked_run_iff_exists_survivor_gap_ge := by
  -- Take the wheels and a length L. Two directions.
  intro limit L
  constructor
  -- First direction: shift the blocked stretch into ordinary numbers (claim above), starting at
  -- s' ≥ 1; it lies inside a survivor gap at least L + 1.
  · rintro ⟨b, s, hrun⟩
    obtain ⟨s', hs'1, hrun'⟩ := hS limit s L b hrun
    exact survivor_gap_of_blocked_run limit L s' hs'1 hrun'
  -- Second direction: a survivor gap a < c with c − a ≥ L + 1 gives a blocked stretch.
  · rintro ⟨a, c, _, _, hac, hbetween, hlen⟩
    -- Use all chosen positions 0 and start at a + 1.
    refine ⟨fun _ => 0, a + 1, fun i hi => ?_⟩
    -- Each number a + 1 + i in the stretch lies strictly between a and c, so some wheel divides it,
    -- putting it at position 0.
    obtain ⟨q, hq, hd⟩ := hbetween (a + 1 + i) (by omega) (by omega)
    exact ⟨⟨q, hq⟩, (ZMod.natCast_eq_zero_iff _ _).mpr hd⟩

end RNS.BlockingRuns
