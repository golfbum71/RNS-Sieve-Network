/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.CRT.Conclusions
import RNSNetwork.Nodes.BlockingRuns.Conclusions

/-!
# Proofs for BlockingRuns

Imports claims only, never other nodes' proofs. `blocked_run_is_shift` is
proved as a step from `CRT`'s `crt_map_bijective`, taken as a named
hypothesis; `longest_blocked_run_eq_max_gap_sub_one` is proved as a step from
`blocked_run_is_shift`. `RNSSolutions/Assemble.lean` joins them up.
-/

namespace RNS.BlockingRuns

open RNS.CRT

/-- **Routine.**

The cycle length is not zero. -/
private theorem primorial_ne_zero (limit : Nat) : primorial_modulus limit ≠ 0 := by
  unfold primorial_modulus
  exact Finset.prod_ne_zero_iff.mpr fun q hq => (Finset.mem_filter.mp hq).2.ne_zero

/-- **Routine.**

Every active wheel divides the cycle length. -/
private theorem dvd_primorial {limit q : Nat} (hq : q ∈ active_primes limit) :
    q ∣ primorial_modulus limit :=
  Finset.dvd_prod_of_mem id hq

/-- **Routine.**

1 survives every wheel. -/
private theorem one_survives (limit : Nat) : ∀ q ∈ active_primes limit, ¬ q ∣ 1 := by
  -- If a wheel divided 1, it would be at most 1, but wheels are primes, at least 2.
  intro q hq h
  have := (Finset.mem_filter.mp hq).2.one_lt
  have := Nat.le_of_dvd Nat.one_pos h
  omega

/-- **Routine.**

Adding multiples of the cycle length keeps a survivor a survivor. -/
private theorem survives_add (limit n k : Nat) (h : ∀ q ∈ active_primes limit, ¬ q ∣ n) :
    ∀ q ∈ active_primes limit, ¬ q ∣ n + primorial_modulus limit * k := by
  -- The wheel divides the multiple of the cycle, so if it divided the sum it would divide n.
  intro q hq hd
  exact h q hq ((Nat.dvd_add_left (Dvd.dvd.mul_right (dvd_primorial hq) k)).mp hd)

/-- **Every setting of the wheels is a shift of the ordinary sieve**, as a step
from the Chinese Remainder Theorem. -/
theorem blocked_run_is_shift_step (hC : crt_map_bijective) : blocked_run_is_shift := by
  -- Take the wheels, a start s, a length L, a choice of blocked positions b, and a stretch they
  -- cover.
  intro limit s L b hrun
  -- The cycle length is not zero.
  have hP := primorial_ne_zero limit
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
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_primorial q.2)
  -- and (s + i) + x + cycle sits at b(q) − b(q) + 0 = 0 on q.
  have e : s + x.val + primorial_modulus limit + i = (s + i) + x.val + primorial_modulus limit := by
    omega
  rw [e, Nat.cast_add, Nat.cast_add, hq, hc q, hPq, add_neg_cancel, add_zero]

/-- **The longest blocked run is one less than the largest survivor gap**, as a
step from `blocked_run_is_shift`. -/
theorem longest_blocked_run_eq_max_gap_sub_one_step (hS : blocked_run_is_shift) :
    longest_blocked_run_eq_max_gap_sub_one := by
  classical
  -- Take the wheels and a length L.
  intro limit L
  -- The cycle length is positive.
  have hP := Nat.pos_of_ne_zero (primorial_ne_zero limit)
  -- Two directions.
  constructor
  -- First direction: a blocked stretch gives a survivor gap at least L + 1.
  · rintro ⟨b, s, hrun⟩
    -- Shift the stretch into ordinary numbers (claim above), starting at s' ≥ 1.
    obtain ⟨s', hs'1, hrun'⟩ := hS limit s L b hrun
    -- Two cases on L.
    by_cases hL : L = 0
    · -- no run to place: take 1 and the next survivor after it
      subst hL
      -- There is a survivor after 1 (1 plus one cycle survives).
      have hex : ∃ m, 1 < m ∧ ∀ q ∈ active_primes limit, ¬ q ∣ m :=
        ⟨1 + primorial_modulus limit * 1, by omega, survives_add limit 1 1 (one_survives limit)⟩
      -- Use 1 and the first survivor after it; nothing between them survives.
      refine ⟨1, Nat.find hex, one_survives limit, (Nat.find_spec hex).2, (Nat.find_spec hex).1,
        fun m hm1 hm2 => ?_, by have := (Nat.find_spec hex).1; omega⟩
      by_contra hno
      push Not at hno
      exact absurd (Nat.find_min' hex ⟨hm1, hno⟩) (by omega)
    · -- the run sits between the last survivor before it and the first after it
      -- The first number of the stretch is blocked,
      have hblk0 := hrun' 0 (by omega)
      -- so s' is at least 2 (1 survives).
      have hs'2 : 2 ≤ s' := by
        by_contra h
        have h1 : s' = 1 := by omega
        obtain ⟨q, hq, hd⟩ := hblk0
        rw [h1] at hd
        exact one_survives limit q hq (by simpa using hd)
      -- Let P mean "survives every wheel".
      let P := fun n => ∀ q ∈ active_primes limit, ¬ q ∣ n
      -- There is a survivor at or after s' + L.
      have hex : ∃ m, s' + L ≤ m ∧ P m := by
        refine ⟨1 + primorial_modulus limit * (s' + L), ?_, survives_add limit 1 _ (one_survives limit)⟩
        have : s' + L ≤ primorial_modulus limit * (s' + L) := Nat.le_mul_of_pos_left _ hP
        omega
      -- The last survivor at or before s' − 1 exists (1 is one),
      have ha : P (Nat.findGreatest P (s' - 1)) :=
        Nat.findGreatest_spec (m := 1) (by omega) (one_survives limit)
      -- and is at most s' − 1.
      have hale : Nat.findGreatest P (s' - 1) ≤ s' - 1 := Nat.findGreatest_le _
      -- Use that survivor and the first survivor at or after s' + L; the gap is at least L + 1.
      refine ⟨Nat.findGreatest P (s' - 1), Nat.find hex, ha, (Nat.find_spec hex).2,
        by have := (Nat.find_spec hex).1; omega, fun m hm1 hm2 => ?_,
        by have := (Nat.find_spec hex).1; omega⟩
      -- Nothing strictly between them survives:
      by_contra hno
      push Not at hno
      -- below s' it would contradict "last survivor before s'";
      by_cases h1 : m ≤ s' - 1
      · exact Nat.findGreatest_is_greatest hm1 h1 hno
      -- inside the stretch it is blocked;
      · by_cases h2 : m < s' + L
        · obtain ⟨q, hq, hd⟩ := hrun' (m - s') (by omega)
          have e : s' + (m - s') = m := by omega
          rw [e] at hd
          exact hno q hq hd
        -- after the stretch it would contradict "first survivor after".
        · exact absurd (Nat.find_min' hex ⟨by omega, hno⟩) (by omega)
  -- Second direction: a survivor gap a < c with c − a ≥ L + 1 gives a blocked stretch.
  · rintro ⟨a, c, _, _, hac, hbetween, hlen⟩
    -- Use all chosen positions 0 and start at a + 1.
    refine ⟨fun _ => 0, a + 1, fun i hi => ?_⟩
    -- Each number a + 1 + i in the stretch lies strictly between a and c, so some wheel divides it,
    -- putting it at position 0.
    obtain ⟨q, hq, hd⟩ := hbetween (a + 1 + i) (by omega) (by omega)
    exact ⟨⟨q, hq⟩, (ZMod.natCast_eq_zero_iff _ _).mpr hd⟩

end RNS.BlockingRuns
