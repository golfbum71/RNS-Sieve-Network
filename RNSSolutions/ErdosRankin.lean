/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.ErdosRankin.Conclusions
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Proofs for ErdosRankin

Built clean by `lake build RNSSolutions` on 2026-12-26; `#print axioms` shows only
the standard three.

Imports claims only. All five claims are proved outright (no hypotheses):
`erdos_rankin_cover` uses the other four directly, so it needs no line in
`RNSSolutions/Assemble.lean`.
-/

namespace RNS.ErdosRankin

/-- **Routine.** Membership in `primes_in`. -/
theorem mem_primes_in {lo hi p : ℕ} : p ∈ primes_in lo hi ↔ lo < p ∧ p ≤ hi ∧ p.Prime := by
  unfold primes_in
  rw [Finset.mem_filter, Finset.mem_Ioc, and_assoc]

/-- The claim `best_position`: pigeonhole over the positions of the wheel. -/
theorem best_position_holds : best_position := by
  intro A p hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hmaps : ∀ n ∈ A, n % p ∈ Finset.range p :=
    fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hp)
  have hne : (Finset.range p).Nonempty := Finset.nonempty_range_iff.mpr hp.ne'
  have hb : (Finset.range p).card • ((A.card : ℝ) / p) ≤ (A.card : ℝ) :=
    le_of_eq (by rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hp'.ne'])
  obtain ⟨r, hr, hle⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hb
  refine ⟨r, Finset.mem_range.mp hr, ?_⟩
  rw [div_le_iff₀ hp'] at hle
  linarith

/-- The claim `greedy_sieve`: add the wheels one at a time, each time taking the busiest position
among the numbers still uncovered. -/
theorem greedy_sieve_holds : greedy_sieve := by
  intro S A
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => 0, ?_⟩
    have h : A.filter (fun n => ¬ covers ∅ (fun _ => 0) n) = A :=
      Finset.filter_true_of_mem (fun n _ => by simp [covers])
    rw [h, Finset.prod_empty, mul_one]
  | insert p S hpS ih =>
    intro hpos
    have hp0 : 0 < p := hpos p (Finset.mem_insert_self p S)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
    have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp0
    obtain ⟨a', ha'⟩ := ih (fun q hq => hpos q (Finset.mem_insert_of_mem hq))
    obtain ⟨r, hrp, hr⟩ := best_position_holds (A.filter (fun n => ¬ covers S a' n)) p hp0
    refine ⟨Function.update a' p r, ?_⟩
    -- the numbers still uncovered lie outside the busiest position
    have hsub : A.filter (fun n => ¬ covers (insert p S) (Function.update a' p r) n)
        ⊆ (A.filter (fun n => ¬ covers S a' n)).filter (fun n => ¬ n % p = r) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨hn.1, ?_⟩, ?_⟩
      · rintro ⟨q, hq, hqn⟩
        apply hn.2
        have hqp : q ≠ p := fun h => hpS (h ▸ hq)
        exact ⟨q, Finset.mem_insert_of_mem hq, by rw [Function.update_of_ne hqp]; exact hqn⟩
      · intro hnr
        apply hn.2
        exact ⟨p, Finset.mem_insert_self p S, by rw [Function.update_self, Nat.mod_eq_of_lt hrp]; exact hnr⟩
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := A.filter (fun n => ¬ covers S a' n)) (fun n => n % p = r)
    have hsplitR : (((A.filter (fun n => ¬ covers S a' n)).filter (fun n => n % p = r)).card : ℝ)
        + ((A.filter (fun n => ¬ covers S a' n)).filter (fun n => ¬ n % p = r)).card
        = (A.filter (fun n => ¬ covers S a' n)).card := by exact_mod_cast hsplit
    have h1 : ((A.filter (fun n => ¬ covers (insert p S) (Function.update a' p r) n)).card : ℝ)
        ≤ ((A.filter (fun n => ¬ covers S a' n)).filter (fun n => ¬ n % p = r)).card := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : (((A.filter (fun n => ¬ covers S a' n)).filter (fun n => ¬ n % p = r)).card : ℝ)
        ≤ (A.filter (fun n => ¬ covers S a' n)).card * (1 - 1 / (p : ℝ)) := by
      have hfib : ((A.filter (fun n => ¬ covers S a' n)).card : ℝ) / p
          ≤ ((A.filter (fun n => ¬ covers S a' n)).filter (fun n => n % p = r)).card := by
        rw [div_le_iff₀ hpR]; linarith
      have e : ((A.filter (fun n => ¬ covers S a' n)).card : ℝ) * (1 - 1 / (p : ℝ))
          = (A.filter (fun n => ¬ covers S a' n)).card
            - ((A.filter (fun n => ¬ covers S a' n)).card : ℝ) / p := by ring
      rw [e]; linarith
    have hq1 : 0 ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hpR]; exact hp1
      linarith
    have h3 := mul_le_mul_of_nonneg_right ha' hq1
    rw [Finset.prod_insert hpS]
    calc ((A.filter (fun n => ¬ covers (insert p S) (Function.update a' p r) n)).card : ℝ)
        ≤ (A.card * ∏ q ∈ S, (1 - 1 / (q : ℝ))) * (1 - 1 / (p : ℝ)) := h1.trans (h2.trans h3)
      _ = A.card * ((1 - 1 / (p : ℝ)) * ∏ q ∈ S, (1 - 1 / (q : ℝ))) := by ring

/-- The claim `survivor_structure`: a prime factor above `z` must be above a quarter of `x`, and
then any second prime factor would make the number too big. -/
theorem survivor_structure_holds : survivor_structure := by
  intro w z x n hn0 hfac hn
  by_cases hbig : ∃ q, q.Prime ∧ q ∣ n ∧ z < q
  · obtain ⟨q, hq, hqn, hzq⟩ := hbig
    left
    have hxq : x < 4 * q := by
      rcases (hfac q hq hqn).2 with h | h
      · omega
      · exact h
    obtain ⟨m, rfl⟩ := hqn
    by_cases hm : m = 1
    · rw [hm, mul_one]; exact hq
    · exfalso
      have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
      have hm2 : m ≠ 1 := hm
      have hr := Nat.minFac_prime hm2
      have hrm : m.minFac ∣ q * m := Dvd.dvd.mul_left (Nat.minFac_dvd m) q
      have hwr : w < m.minFac := (hfac m.minFac hr hrm).1
      have hrle : m.minFac ≤ m := Nat.minFac_le (Nat.pos_of_ne_zero hm0)
      have h1 : x + 1 ≤ 4 * q := hxq
      have h2 : w + 1 ≤ m := le_trans hwr hrle
      have h3 : (x + 1) * (w + 1) ≤ (4 * q) * m := Nat.mul_le_mul h1 h2
      have h4 : 4 * (q * m) = (4 * q) * m := by ring
      have h5 := lt_of_lt_of_le hn h3
      rw [← h4] at h5
      exact lt_irrefl _ h5
  · right
    intro p hp hpn
    refine ⟨(hfac p hp hpn).1, ?_⟩
    by_contra h
    exact hbig ⟨p, hp, hpn, by omega⟩

/-- The claim `cover_leftovers`: give the leftovers out one at a time, each to a wheel not yet used. -/
theorem cover_leftovers_holds : cover_leftovers := by
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro P _
    exact ⟨fun _ => 0, fun u hu => absurd hu (Finset.notMem_empty u)⟩
  | insert u U huU ih =>
    intro P hcard
    rw [Finset.card_insert_of_notMem huU] at hcard
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p0, hp0⟩ := hPne
    obtain ⟨a', ha'⟩ := ih (P.erase p0) (by rw [Finset.card_erase_of_mem hp0]; omega)
    refine ⟨Function.update a' p0 u, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with h | h
    · rw [h]
      exact ⟨p0, hp0, by rw [Function.update_self]⟩
    · obtain ⟨q, hq, hqv⟩ := ha' v h
      have hqp : q ≠ p0 := Finset.ne_of_mem_erase hq
      exact ⟨q, Finset.mem_of_mem_erase hq, by rw [Function.update_of_ne hqp]; exact hqv⟩

/-- The claim `erdos_rankin_cover`: position 0 on the tiny and upper-middle wheels, the greedy
positions on the wheels from `w` to `z`, and one leftover each on the wheels above a quarter of `x`. -/
theorem erdos_rankin_cover_holds : erdos_rankin_cover := by
  intro w z x y hwz hzx hy hcount
  -- the middle wheels: greedy positions against the primes of the stretch
  obtain ⟨am, ham⟩ := greedy_sieve_holds (primes_in w z) (primes_in x y)
    (fun p hp => (mem_primes_in.mp hp).2.2.pos)
  -- the leftovers: uncovered primes and the numbers built from the middle wheels
  have hU : ((primes_in x y).filter (fun n => ¬ covers (primes_in w z) am n)
      ∪ mid_smooth w z x y).card ≤ (primes_in (x / 4) x).card := by
    have h1 := Finset.card_union_le ((primes_in x y).filter (fun n => ¬ covers (primes_in w z) am n))
      (mid_smooth w z x y)
    have h2 : (((primes_in x y).filter (fun n => ¬ covers (primes_in w z) am n)
        ∪ mid_smooth w z x y).card : ℝ) ≤ (primes_in (x / 4) x).card := by
      have h1' : (((primes_in x y).filter (fun n => ¬ covers (primes_in w z) am n)
          ∪ mid_smooth w z x y).card : ℝ)
          ≤ ((primes_in x y).filter (fun n => ¬ covers (primes_in w z) am n)).card
            + (mid_smooth w z x y).card := by exact_mod_cast h1
      linarith
    exact_mod_cast h2
  obtain ⟨al, hal⟩ := cover_leftovers_holds _ _ hU
  -- the combined setting
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ p, a p = if p ∈ primes_in w z then am p
      else if p ∈ primes_in (x / 4) x then al p else 0 := ⟨_, fun _ => rfl⟩
  refine ⟨fun q => ((a q : ℕ) : ZMod (q : ℕ)), fun i hi => ?_⟩
  have hxn : x < x + 1 + i := by omega
  have hny : x + 1 + i ≤ y := by omega
  -- it is enough to find a wheel q ≤ x on whose blocked position the number lands
  suffices h : ∃ q, q.Prime ∧ q ≤ x ∧ (x + 1 + i) % q = a q % q by
    obtain ⟨q, hq, hqx, hqn⟩ := h
    have hqA : q ∈ active_primes (x + 1) := by
      unfold active_primes
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hq⟩
    exact ⟨⟨q, hqA⟩, (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hqn⟩
  by_cases hsmall : ∃ p, p.Prime ∧ p ∣ x + 1 + i ∧ (p ≤ w ∨ (z < p ∧ 4 * p ≤ x))
  · -- a tiny or upper-middle wheel: position 0
    obtain ⟨p, hp, hpn, hpw⟩ := hsmall
    have hnotmid : p ∉ primes_in w z := by
      rw [mem_primes_in]; rintro ⟨h1, h2, _⟩; omega
    have hnotlarge : p ∉ primes_in (x / 4) x := by
      rw [mem_primes_in]; rintro ⟨h1, h2, _⟩; omega
    refine ⟨p, hp, by omega, ?_⟩
    rw [ha p, if_neg hnotmid, if_neg hnotlarge, Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd hpn
  · have hfac : ∀ p, p.Prime → p ∣ x + 1 + i → w < p ∧ (p ≤ z ∨ x < 4 * p) := by
      intro p hp hpn
      have h := fun h' => hsmall ⟨p, hp, hpn, h'⟩
      constructor
      · by_contra h1; exact h (Or.inl (by omega))
      · by_contra h1; exact h (Or.inr ⟨by omega, by omega⟩)
    have h4n : 4 * (x + 1 + i) < (x + 1) * (w + 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 4 hny) hy
    -- covered by a large wheel once it is a leftover
    have hlarge : x + 1 + i ∈ ((primes_in x y).filter (fun n => ¬ covers (primes_in w z) am n)
        ∪ mid_smooth w z x y) → ∃ q, q.Prime ∧ q ≤ x ∧ (x + 1 + i) % q = a q % q := by
      intro hU'
      obtain ⟨p, hp, hpn⟩ := hal _ hU'
      have hp' := mem_primes_in.mp hp
      have hnotmid : p ∉ primes_in w z := by
        rw [mem_primes_in]; rintro ⟨h1, h2, _⟩; omega
      refine ⟨p, hp'.2.2, hp'.2.1, ?_⟩
      rw [ha p, if_neg hnotmid, if_pos hp]
      exact hpn
    rcases survivor_structure_holds w z x (x + 1 + i) (by omega) hfac h4n with hprime | hsm
    · have hnQ : x + 1 + i ∈ primes_in x y := mem_primes_in.mpr ⟨hxn, hny, hprime⟩
      by_cases hcov : covers (primes_in w z) am (x + 1 + i)
      · obtain ⟨p, hp, hpn⟩ := hcov
        have hp' := mem_primes_in.mp hp
        refine ⟨p, hp'.2.2, by omega, ?_⟩
        rw [ha p, if_pos hp]
        exact hpn
      · exact hlarge (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnQ, hcov⟩))
    · apply hlarge
      apply Finset.mem_union_right
      unfold mid_smooth
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hxn, hny⟩, fun p hp => ?_⟩
      rw [Nat.mem_primeFactors] at hp
      exact hsm p hp.1 hp.2.1

end RNS.ErdosRankin

#print axioms RNS.ErdosRankin.best_position_holds
#print axioms RNS.ErdosRankin.greedy_sieve_holds
#print axioms RNS.ErdosRankin.survivor_structure_holds
#print axioms RNS.ErdosRankin.cover_leftovers_holds
#print axioms RNS.ErdosRankin.erdos_rankin_cover_holds
