/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.PillaiBrauer.Conclusions
import Mathlib.Data.Nat.Prime.Basic             -- `Nat.minFac_prime`
import Mathlib.Tactic.NormNum.Prime             -- `norm_num` deciding small numbers prime
import Mathlib.Tactic.IntervalCases

/-!
# Proofs for PillaiBrauer

Imports claims only, never other nodes' proofs. Rests on no other node.

* `pillai_witness_17` is a finite check by `decide` on the run 2184, ..., 2200
  and the six wheels; `pillai_witness_17_repeats` follows from it for every
  number of cycles, because each of the six wheels divides 30030.
* `pillai_sixteen` reduces, through `coprime_of_good`, to a check that depends
  only on the start's position on the cycle 30030. That check is a Boolean
  program run by Lean's kernel (`decide +kernel`), split into 30 blocks of 1001
  starts each so that no single kernel check is too large for the build.
-/

namespace RNS.PillaiBrauer

/-- **The run of 17 from 2184**, by direct check. -/
theorem pillai_witness_17_holds : pillai_witness_17 := by
  unfold pillai_witness_17 small_wheels
  -- Lean checks all 17 members directly.
  decide

/-- Every wheel up to 13 divides the cycle 30030. -/
private theorem small_wheels_dvd_cycle : ∀ p ∈ small_wheels, p ∣ 30030 := by
  unfold small_wheels
  -- 2, 3, 5, 7, 11 and 13 each divide 30030; checked directly.
  decide

/-- Every wheel up to 13 is at least 2. -/
private theorem small_wheels_ge_two : ∀ p ∈ small_wheels, 2 ≤ p := by
  unfold small_wheels
  decide

/-- A wheel up to 13 dividing a member of the run from 2184 also divides the
same member of the run shifted by `m` cycles. -/
private theorem dvd_shift {p m i : Nat} (hp : p ∈ small_wheels) (h : p ∣ 2184 + i) :
    p ∣ 30030 * m + 2184 + i := by
  -- Split off the whole cycles.
  have e : 30030 * m + 2184 + i = 30030 * m + (2184 + i) := by omega
  rw [e]
  -- The wheel divides the cycles part and the original member, so it divides the sum.
  exact Nat.dvd_add (Dvd.dvd.mul_right (small_wheels_dvd_cycle p hp) m) h

/-- **The run repeats with the cycle**, from the run of 17 from 2184. -/
theorem pillai_witness_17_repeats_holds : pillai_witness_17_repeats := by
  -- Take a shift m and a member i.
  intro m i hi
  -- The original run gives another member j and a wheel p dividing both.
  obtain ⟨j, hj, hji, p, hp, hpi, hpj⟩ := pillai_witness_17_holds i hi
  refine ⟨j, hj, hji, ?_⟩
  -- p divides both shifted members, hence their common factor,
  have hdvd : p ∣ Nat.gcd (30030 * m + 2184 + i) (30030 * m + 2184 + j) :=
    Nat.dvd_gcd (dvd_shift hp hpi) (dvd_shift hp hpj)
  -- which is positive,
  have hpos : 0 < Nat.gcd (30030 * m + 2184 + i) (30030 * m + 2184 + j) :=
    Nat.gcd_pos_of_pos_left _ (by omega)
  -- so it is at least p,
  have hle := Nat.le_of_dvd hpos hdvd
  -- and p is at least 2, so the common factor is above 1.
  have h2 := small_wheels_ge_two p hp
  omega

end RNS.PillaiBrauer

#print axioms RNS.PillaiBrauer.pillai_witness_17_holds
#print axioms RNS.PillaiBrauer.pillai_witness_17_repeats_holds

/-! ## Pillai's theorem for runs of up to 16

Two members of a run of at most 16 consecutive numbers differ by at most 15,
so a prime dividing both divides their difference and is one of the wheels
2, 3, 5, 7, 11, 13. Hence a member is coprime to every other member as soon
as each of those wheels dividing it has no other multiple in the run, and
that depends only on the run's start modulo the cycle 30030. A Boolean
program, evaluated by the kernel (`decide +kernel`, no extra axiom), finds
such a member for every start in the cycle and every length from 1 to 16
(30 blocks of 1001 starts, each its own kernel check).
-/

namespace RNS.PillaiBrauer

/-- The member at position `i` of the run of length `k` starting at `r`
passes every wheel up to 13: either the wheel does not divide it, or the
wheel has no other multiple in the run. -/
private def goodAt (r k i : Nat) : Bool :=
  [2, 3, 5, 7, 11, 13].all fun p => (r + i) % p != 0 || (decide (i < p) && decide (k ≤ i + p))

/-- **Routine.** The pass checker is correct. -/
private theorem goodAt_spec {r k i : Nat} (h : goodAt r k i = true) :
    ∀ p ∈ [2, 3, 5, 7, 11, 13], (r + i) % p ≠ 0 ∨ (i < p ∧ k ≤ i + p) := by
  intro p hp
  unfold goodAt at h
  -- Read the checker's answer for this wheel.
  have := List.all_eq_true.mp h p hp
  simpa [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] using this

/-- Some position below `b` passes. -/
private def someGood (r k : Nat) : Nat → Bool
  | 0 => false
  | i + 1 => goodAt r k i || someGood r k i

/-- **Routine.** The "some position passes" checker is correct. -/
private theorem someGood_spec {r k : Nat} :
    ∀ b, someGood r k b = true → ∃ i < b, goodAt r k i = true
  -- With no positions, the checker says no.
  | 0, h => by simp [someGood] at h
  -- Otherwise either position b passes or an earlier one does.
  | b + 1, h => by
    simp only [someGood, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨b, by omega, h⟩
    · obtain ⟨i, hi, hg⟩ := someGood_spec b h
      exact ⟨i, by omega, hg⟩

/-- Every length from 1 to `K` has a passing position. -/
private def allK (r : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => someGood r (k + 1) (k + 1) && allK r k

/-- **Routine.** The "every length" checker is correct. -/
private theorem allK_spec {r : Nat} :
    ∀ K, allK r K = true → ∀ k, 1 ≤ k → k ≤ K → someGood r k k = true
  -- Nothing to check for K = 0.
  | 0, _, k, h1, h2 => by exfalso; omega
  -- For K + 1: either the length is K + 1 (checked first) or it is at most K (the rest).
  | K + 1, h, k, h1, h2 => by
    simp only [allK, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge k (K + 1) with hk | hk
    · exact allK_spec K h.2 k h1 (by omega)
    · have hkK : k = K + 1 := by omega
      subst hkK
      exact h.1

/-- Every start from `lo` up to `lo + len` passes for all lengths up to 16. -/
private def allIn (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => allK (lo + len) 16 && allIn lo len

/-- **Routine.** The "every start" checker is correct. -/
private theorem allIn_spec {lo : Nat} :
    ∀ len, allIn lo len = true → ∀ r, lo ≤ r → r < lo + len → allK r 16 = true
  -- Nothing to check for an empty range.
  | 0, _, r, h1, h2 => by exfalso; omega
  -- One more start: either it is the new last one or in the old range.
  | len + 1, h, r, h1, h2 => by
    simp only [allIn, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge r (lo + len) with hr | hr
    · exact allIn_spec len h.2 r h1 hr
    · have hrl : r = lo + len := by omega
      subst hrl
      exact h.1

/-! The cycle 30030 in 30 blocks of 1001 starts, each checked by the kernel separately: one check
over the whole cycle is too large for the build. -/

private theorem block_0 : allIn 0 1001 = true := by decide +kernel
private theorem block_1 : allIn 1001 1001 = true := by decide +kernel
private theorem block_2 : allIn 2002 1001 = true := by decide +kernel
private theorem block_3 : allIn 3003 1001 = true := by decide +kernel
private theorem block_4 : allIn 4004 1001 = true := by decide +kernel
private theorem block_5 : allIn 5005 1001 = true := by decide +kernel
private theorem block_6 : allIn 6006 1001 = true := by decide +kernel
private theorem block_7 : allIn 7007 1001 = true := by decide +kernel
private theorem block_8 : allIn 8008 1001 = true := by decide +kernel
private theorem block_9 : allIn 9009 1001 = true := by decide +kernel
private theorem block_10 : allIn 10010 1001 = true := by decide +kernel
private theorem block_11 : allIn 11011 1001 = true := by decide +kernel
private theorem block_12 : allIn 12012 1001 = true := by decide +kernel
private theorem block_13 : allIn 13013 1001 = true := by decide +kernel
private theorem block_14 : allIn 14014 1001 = true := by decide +kernel
private theorem block_15 : allIn 15015 1001 = true := by decide +kernel
private theorem block_16 : allIn 16016 1001 = true := by decide +kernel
private theorem block_17 : allIn 17017 1001 = true := by decide +kernel
private theorem block_18 : allIn 18018 1001 = true := by decide +kernel
private theorem block_19 : allIn 19019 1001 = true := by decide +kernel
private theorem block_20 : allIn 20020 1001 = true := by decide +kernel
private theorem block_21 : allIn 21021 1001 = true := by decide +kernel
private theorem block_22 : allIn 22022 1001 = true := by decide +kernel
private theorem block_23 : allIn 23023 1001 = true := by decide +kernel
private theorem block_24 : allIn 24024 1001 = true := by decide +kernel
private theorem block_25 : allIn 25025 1001 = true := by decide +kernel
private theorem block_26 : allIn 26026 1001 = true := by decide +kernel
private theorem block_27 : allIn 27027 1001 = true := by decide +kernel
private theorem block_28 : allIn 28028 1001 = true := by decide +kernel
private theorem block_29 : allIn 29029 1001 = true := by decide +kernel

/-- The whole cycle 30030 passes. -/
-- Take a start r in the cycle.
private theorem cycle_checked : ∀ r, r < 30030 → allK r 16 = true := by
  -- It falls in block r / 1001,
  intro r hr
  have hb : r / 1001 < 30 := by omega
  -- which covers starts from (r / 1001) × 1001 up to that plus 1001.
  have hlo : r / 1001 * 1001 ≤ r := Nat.div_mul_le_self r 1001
  have hhi : r < r / 1001 * 1001 + 1001 := by omega
  generalize r / 1001 = b at hb hlo hhi
  -- Use that block's check (30 cases).
  interval_cases b
  · exact allIn_spec 1001 block_0 r (by omega) (by omega)
  · exact allIn_spec 1001 block_1 r (by omega) (by omega)
  · exact allIn_spec 1001 block_2 r (by omega) (by omega)
  · exact allIn_spec 1001 block_3 r (by omega) (by omega)
  · exact allIn_spec 1001 block_4 r (by omega) (by omega)
  · exact allIn_spec 1001 block_5 r (by omega) (by omega)
  · exact allIn_spec 1001 block_6 r (by omega) (by omega)
  · exact allIn_spec 1001 block_7 r (by omega) (by omega)
  · exact allIn_spec 1001 block_8 r (by omega) (by omega)
  · exact allIn_spec 1001 block_9 r (by omega) (by omega)
  · exact allIn_spec 1001 block_10 r (by omega) (by omega)
  · exact allIn_spec 1001 block_11 r (by omega) (by omega)
  · exact allIn_spec 1001 block_12 r (by omega) (by omega)
  · exact allIn_spec 1001 block_13 r (by omega) (by omega)
  · exact allIn_spec 1001 block_14 r (by omega) (by omega)
  · exact allIn_spec 1001 block_15 r (by omega) (by omega)
  · exact allIn_spec 1001 block_16 r (by omega) (by omega)
  · exact allIn_spec 1001 block_17 r (by omega) (by omega)
  · exact allIn_spec 1001 block_18 r (by omega) (by omega)
  · exact allIn_spec 1001 block_19 r (by omega) (by omega)
  · exact allIn_spec 1001 block_20 r (by omega) (by omega)
  · exact allIn_spec 1001 block_21 r (by omega) (by omega)
  · exact allIn_spec 1001 block_22 r (by omega) (by omega)
  · exact allIn_spec 1001 block_23 r (by omega) (by omega)
  · exact allIn_spec 1001 block_24 r (by omega) (by omega)
  · exact allIn_spec 1001 block_25 r (by omega) (by omega)
  · exact allIn_spec 1001 block_26 r (by omega) (by omega)
  · exact allIn_spec 1001 block_27 r (by omega) (by omega)
  · exact allIn_spec 1001 block_28 r (by omega) (by omega)
  · exact allIn_spec 1001 block_29 r (by omega) (by omega)

/-- **Routine.** Each wheel up to 13 divides 30030. -/
private theorem list_wheels_dvd_cycle : ∀ q ∈ [2, 3, 5, 7, 11, 13], q ∣ 30030 := by
  decide

/-- **Routine.**

A prime dividing a positive number at most 15 is one of the wheels up to 13. -/
private theorem prime_le_fifteen_mem {q d : Nat} (hq : q.Prime) (hd : 0 < d) (hqd : q ∣ d)
    (hd15 : d ≤ 15) : q ∈ [2, 3, 5, 7, 11, 13] := by
  -- q is at least 2 and at most d ≤ 15,
  have h2 := hq.two_le
  have hle := Nat.le_of_dvd hd hqd
  have hq15 : q ≤ 15 := by omega
  -- so it is one of the primes up to 13 (check each candidate).
  interval_cases q <;> first | decide | (exfalso; norm_num at hq)

/-- **Key.**

A passing position is coprime to every other member of the run. -/
private theorem coprime_of_good (n k i j : Nat) (hik : i < k) (hjk : j < k) (hji : j ≠ i)
    (hk : k ≤ 16)
    (hg : ∀ p ∈ [2, 3, 5, 7, 11, 13], (n % 30030 + i) % p ≠ 0 ∨ (i < p ∧ k ≤ i + p)) :
    Nat.Coprime (n + i) (n + j) := by
  -- Suppose the two members shared a factor.
  by_contra hne
  -- Let q be the smallest prime factor of their common factor.
  have hq : (Nat.gcd (n + i) (n + j)).minFac.Prime := Nat.minFac_prime hne
  -- q divides both members.
  have hqi : (Nat.gcd (n + i) (n + j)).minFac ∣ n + i :=
    (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hqj : (Nat.gcd (n + i) (n + j)).minFac ∣ n + j :=
    (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  generalize (Nat.gcd (n + i) (n + j)).minFac = q at hq hqi hqj
  -- If q is a wheel up to 13, the member at i is a multiple of q (its position on the cycle shows
  -- this).
  have hmod_of (hmem : q ∈ [2, 3, 5, 7, 11, 13]) : (n % 30030 + i) % q = 0 := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd n (list_wheels_dvd_cycle q hmem), ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hqi
  -- Two cases on the order of i and j.
  rcases Nat.lt_or_gt_of_ne hji with hlt | hlt
  · -- the other member comes first
    have hd : q ∣ i - j := by
      have h := Nat.dvd_sub hqi hqj
      rwa [show n + i - (n + j) = i - j by omega] at h
    have hmem := prime_le_fifteen_mem hq (by omega) hd (by omega)
    rcases hg q hmem with h | ⟨hiq, _⟩
    · exact h (hmod_of hmem)
    · have := Nat.le_of_dvd (by omega) hd
      omega
  · -- the other member comes later
    have hd : q ∣ j - i := by
      have h := Nat.dvd_sub hqj hqi
      rwa [show n + j - (n + i) = j - i by omega] at h
    -- q divides the difference j − i, which is at most 15, so q is a wheel up to 13;
    have hmem := prime_le_fifteen_mem hq (by omega) hd (by omega)
    -- the checker says either q does not divide the member at i (contradiction), or q has no other
    -- multiple after i in the run (but the member at j is one).
    rcases hg q hmem with h | ⟨_, hkq⟩
    · exact h (hmod_of hmem)
    · have := Nat.le_of_dvd (by omega) hd
      omega

/-- The claim `pillai_sixteen` (Pillai).

**Pillai's theorem for runs of up to 16**, proved: by the cycle check and
`coprime_of_good`. -/
theorem pillai_sixteen_holds : pillai_sixteen := by
  -- Take a start n and a length k from 1 to 16.
  intro n k hk1 hk16
  -- The start's position on the cycle passed the check for all lengths up to 16,
  have hall := cycle_checked (n % 30030) (Nat.mod_lt _ (by norm_num))
  -- so some position i passes for length k,
  obtain ⟨i, hik, hgood⟩ := someGood_spec k (allK_spec 16 hall k hk1 hk16)
  -- and that member is coprime to every other member (key lemma).
  exact ⟨i, hik, fun j hjk hji => coprime_of_good n k i j hik hjk hji hk16 (goodAt_spec hgood)⟩

end RNS.PillaiBrauer

#print axioms RNS.PillaiBrauer.pillai_sixteen_holds
