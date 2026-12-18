/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.TerrasStoppingTime.Conclusions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Proofs for TerrasStoppingTime

Status: all five claims built clean on GitHub, 2026-11-29; `#print axioms`
shows only the standard axioms.

Every claim here rests on `CollatzHub` claims, taken as named hypotheses:

* `shape_realized_step` uses `ending_decides` and `fork_rules`. It builds the
  ending one binary digit at a time: keep the ending `r`, or switch to
  `r + 2^n`. Both make the same first `n` steps, and they take opposite steps
  next.
* `terras_values_step` uses the same two. In the forward direction, the step
  just before the coefficient stopping time cannot be odd, because one odd
  step multiplies by 3 and one step only doubles the bar. So the odd steps
  `u` satisfy `2^(k-1) < 3^u < 2^k`, and `u` is the largest power of 3 not
  above `2^k`. In the backward direction, take the shape with `u` odd steps
  first and then only halvings; `shape_realized` gives a number with that
  shape.
* `coeff_stop_coset_step` uses `ending_decides`.
* `paradox_block_step` uses `syr_carry`: the `t`-th member lands `3^u · t`
  above where `r` lands, so the comparison is linear in `t`.
* `coeff_stop_le_stop_step` uses `syr_landing`. While the growth factor is
  above 1, the number after `k` steps is at least the factor times the start,
  so it cannot be below the start.
-/

namespace RNS.TerrasStoppingTime

open RNS.CollatzHub

/-- **Routine.**

Odd steps counted from the end: one more step adds 1 exactly when the number
reached is odd. -/
private theorem tOdd_last (x n : Nat) :
    tOdd x (n + 1) = tOdd x n + (if syr^[n] x % 2 = 1 then 1 else 0) := by
  -- Build up n.
  induction n generalizing x with
  -- n = 0: both sides are the first step's indicator.
  | zero =>
    show (if x % 2 = 1 then 1 else 0) + 0 = 0 + (if x % 2 = 1 then 1 else 0)
    rw [Nat.add_zero, Nat.zero_add]
  -- n + 1: split off the first step and use the claim for the next number.
  | succ n ih =>
    -- n + 1 steps from x are n steps from the next number (a lemma, not an unfolding, since
    -- Lean v4.38).
    rw [show syr^[n + 1] x = syr^[n] (syr x) from Function.iterate_succ_apply syr n x]
    show (if x % 2 = 1 then 1 else 0) + tOdd (syr x) (n + 1)
        = ((if x % 2 = 1 then 1 else 0) + tOdd (syr x) n)
          + (if syr^[n] (syr x) % 2 = 1 then 1 else 0)
    rw [ih (syr x), Nat.add_assoc]

/-- **Routine.**

Two numbers with the same odd-step counts at `i` and `i + 1` take the same
step `i`. -/
private theorem same_step {x y i : Nat} (h0 : tOdd x i = tOdd y i)
    (h1 : tOdd x (i + 1) = tOdd y (i + 1)) :
    (syr^[i] x % 2 = 1 ↔ syr^[i] y % 2 = 1) := by
  -- Write both counts at i + 1 as the count at i plus the step-i indicator; the counts at i agree,
  -- so the indicators do.
  rw [tOdd_last, tOdd_last, h0] at h1
  constructor <;> intro h <;> split_ifs at h1 <;> omega

/-- The claim `shape_realized`, from CollatzHub's `ending_decides` and `fork_rules`. -/
theorem shape_realized_step (hend : ending_decides) (hfork : fork_rules) :
    shape_realized := by
  unfold shape_realized
  unfold fork_rules at hfork
  -- Take a pattern s and a length n.
  intro s n
  -- Build up n.
  induction n with
  -- n = 0: the number 0 works (there are no steps to match).
  | zero => exact ⟨0, by norm_num, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  -- n + 1: take r below 2^n following the first n steps of s.
  | succ n ih =>
    obtain ⟨r, hr, hpar⟩ := ih
    -- If r's step n already matches s, keep r.
    by_cases hgood : (syr^[n] r % 2 = 1 ↔ s n = true)
    · refine ⟨r, ?_, ?_⟩
      -- r is below 2^n, hence below 2^(n+1).
      · rw [pow_succ]; omega
      -- Its steps match s up to n.
      · intro i hi
        by_cases hin : i < n
        · exact hpar i hin
        · have hieq : i = n := by omega
          subst hieq
          exact hgood
    -- Otherwise use r + 2^n.
    · refine ⟨r + 2 ^ n, ?_, ?_⟩
      -- It is below 2^(n+1).
      · rw [pow_succ]; omega
      -- Its steps agree with r's before step n (adding 2^n does not change the first n odd-step
      -- counts),
      · intro i hi
        have h0 : tOdd (r + 2 ^ n) i = tOdd r i := by
          have := hend i r n 1 (by omega)
          rwa [Nat.mul_one] at this
        by_cases hin : i < n
        · have h1 : tOdd (r + 2 ^ n) (i + 1) = tOdd r (i + 1) := by
            have := hend (i + 1) r n 1 (by omega)
            rwa [Nat.mul_one] at this
          -- so they match s there.
          rw [same_step h0 h1]
          exact hpar i hin
        -- At step n, adding 2^n flips the parity (fork rule), which now matches s.
        · have hieq : i = n := by omega
          subst hieq
          have hne := hfork.1 i r
          cases hs : s i <;> simp only [hs] at hgood ⊢ <;> simp at hgood ⊢ <;> omega

/-- The claim `terras_values` (Terras). -/
theorem terras_values_step (hend : ending_decides) (hfork : fork_rules) :
    terras_values := by
  unfold terras_values TerrasTest
  -- Take a step count k.
  intro k
  -- Two directions.
  constructor
  · -- a coefficient stopping time passes Terras's test
    -- Take x with coefficient stopping time k: at k the growth factor 3^(odd steps)/2^k first drops
    -- below 1.
    rintro ⟨x, hx⟩
    unfold IsCoeffStop at hx
    obtain ⟨hk1, hlow, hhigh⟩ := hx
    -- k = 1 passes the test.
    by_cases hk : k = 1
    · exact Or.inl hk
    -- Otherwise write k = j + 1 with j at least 1.
    right
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj1 : 1 ≤ j := by omega
    -- At j the factor was still above 1: 2^j < 3^(odd steps at j).
    have hprev : 2 ^ j < 3 ^ tOdd x j := hhigh j hj1 (Nat.lt_succ_self j)
    -- Step j must have been a halving:
    have hsucc := tOdd_last x j
    have hsame : tOdd x (j + 1) = tOdd x j := by
      -- an odd step would multiply the factor by 3/2 and keep it above 1.
      split_ifs at hsucc with hodd
      · exfalso
        rw [hsucc, pow_succ, pow_succ] at hlow
        omega
      · simpa using hsucc
    -- So the odd-step count at k equals that at j.
    rw [hsame] at hlow
    -- Hence 3^(odd steps) is the largest power of 3 not above 2^k,
    have hlog : Nat.log 3 (2 ^ (j + 1)) = tOdd x j := by
      refine (Nat.log_eq_iff (Or.inr ⟨by norm_num, by positivity⟩)).mpr ⟨le_of_lt hlow, ?_⟩
      rw [pow_succ, pow_succ]
      omega
    -- and it is above 2^(k−1) = 2^j.
    rw [Nat.add_sub_cancel, hlog]
    exact hprev
  · -- Terras's test gives a number with that coefficient stopping time
    intro htest
    -- Two cases from the test.
    rcases htest with hk | hgap
    -- k = 1: the number 0 has coefficient stopping time 1.
    · subst hk
      refine ⟨0, ?_⟩
      unfold IsCoeffStop
      exact ⟨le_refl 1, by decide, fun i hi1 hi => absurd hi (by omega)⟩
    -- the step count is at least 1
    have hk1 : 1 ≤ k := by
      -- k = 0 would fail the test (log of 1 is 0).
      by_contra hk0
      have hk0' : k = 0 := by omega
      subst hk0'
      simp [Nat.log_one_right] at hgap
    -- Let b be the exponent of the largest power of 3 not above 2^k.
    set b := Nat.log 3 (2 ^ k) with hbdef
    -- 3^b ≤ 2^k.
    have hb_le : 3 ^ b ≤ 2 ^ k := Nat.pow_log_le_self 3 (by positivity)
    -- 3^b is odd ...
    have h3odd : 3 ^ b % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    -- ... and 2^k is even,
    have h2even : 2 ^ k % 2 = 0 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ]; omega
    -- so 3^b < 2^k strictly.
    have hb_lt : 3 ^ b < 2 ^ k := by omega
    -- b is below k (3^k is at least 2^k).
    have hbk : b < k := by
      by_contra hbk
      have h1 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
      have h2 : 3 ^ k ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    -- the shape: `b` odd steps, then only halvings
    -- Take a number x following the pattern "b odd steps, then halvings" for k steps.
    obtain ⟨x, -, hpar⟩ := shape_realized_step hend hfork (fun i => decide (i < b)) k
    -- Its odd-step count after i steps is the smaller of i and b.
    have hcount : ∀ i, i ≤ k → tOdd x i = min i b := by
      intro i
      induction i with
      | zero => intro _; simp [tOdd]
      | succ i ih =>
        intro hi
        rw [tOdd_last, ih (by omega)]
        have hp := hpar i (by omega)
        -- Before b, each step is odd: add 1.
        by_cases hib : i < b
        · have hodd : syr^[i] x % 2 = 1 := hp.mpr (by simp [hib])
          rw [ite_eq_left hodd]
          omega
        -- From b on, each step is a halving: add 0.
        · have hev : ¬ syr^[i] x % 2 = 1 := fun h => hib (by simpa using hp.mp h)
          rw [ite_eq_right hev]
          omega
    -- Check that k is its coefficient stopping time:
    refine ⟨x, ?_⟩
    unfold IsCoeffStop
    refine ⟨hk1, ?_, ?_⟩
    -- at k the factor 3^b / 2^k is below 1;
    · rw [hcount k le_rfl, min_eq_right hbk.le]
      exact hb_lt
    -- before k it is above 1:
    · intro i hi1 hik
      rw [hcount i hik.le]
      -- up to b the count is i, and 3^i > 2^i;
      by_cases hib : i ≤ b
      · rw [min_eq_left hib]
        exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
      -- after b the count is b, and 3^b > 2^(k−1) ≥ 2^i.
      · rw [min_eq_right (show b ≤ i by omega)]
        have hle : 2 ^ i ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact lt_of_le_of_lt hle hgap

/-- The claim `coeff_stop_coset` (Terras), from CollatzHub's `ending_decides`. -/
theorem coeff_stop_coset_step (hend : ending_decides) : coeff_stop_coset := by
  unfold coeff_stop_coset IsCoeffStop
  -- Take x with coefficient stopping time k, and any q.
  rintro x k q ⟨hk1, hlow, hhigh⟩
  refine ⟨hk1, ?_, ?_⟩
  -- At k: x + 2^k q has the same odd-step count as x (the first k steps only see the remainder on
  -- 2^k).
  · rw [hend k x k q le_rfl]
    exact hlow
  -- Before k: the same.
  · intro i hi1 hik
    rw [hend i x k q hik.le]
    exact hhigh i hi1 hik

/-- The claim `coeff_stop_le_stop` (Terras), from CollatzHub's `syr_landing`. -/
theorem coeff_stop_le_stop_step (hland : syr_landing) : coeff_stop_le_stop := by
  unfold coeff_stop_le_stop IsCoeffStop IsStop
  -- Take x with coefficient stopping time j and stopping time k.
  rintro x j k ⟨_, _, hjhigh⟩ ⟨hk1, hkdrop, _⟩
  -- Suppose k came before j.
  by_contra hjk
  have hkj : k < j := by omega
  -- At k the growth factor is still above 1: 2^k < 3^(odd steps).
  have hgrow : 2 ^ k < 3 ^ tOdd x k := hjhigh k hk1 hkj
  -- Landing law: 2^k × (number after k steps) ≥ 3^(odd steps) × x.
  have hl := hland k x
  -- x is positive.
  have hx : 0 < x := by omega
  have hpos : 0 < 2 ^ k := by positivity
  -- The stopping time means the number after k steps is below x, so 2^k × (it) < 2^k × x,
  have h1 : 2 ^ k * syr^[k] x < 2 ^ k * x := mul_lt_mul_of_pos_left hkdrop hpos
  -- and 2^k × x < 3^(odd steps) × x.
  have h2 : 2 ^ k * x < 3 ^ tOdd x k * x := mul_lt_mul_of_pos_right hgrow hx
  -- Together these contradict the landing law.
  omega

/-- The claim `paradox_block`, from CollatzHub's carry law (`syr_carry`). -/
theorem paradox_block_step (hcarry : syr_carry) : paradox_block := by
  unfold paradox_block
  -- Take j, the class r, the member t, with a shrinking pattern.
  intro j r t hgap
  -- Carry law: after j steps, r + 2^j t becomes (where r lands) + 3^(odd steps) t.
  rw [hcarry j r t, Nat.sub_mul]
  -- 3^(odd steps) t ≤ 2^j t.
  have hle : 3 ^ tOdd r j * t ≤ 2 ^ j * t := Nat.mul_le_mul_right t hgap.le
  -- So "comes back up to the start" rearranges to r + (2^j − 3^(odd steps)) t ≤ where r lands.
  constructor <;> intro h <;> omega

end RNS.TerrasStoppingTime

#print axioms RNS.TerrasStoppingTime.paradox_block_step
#print axioms RNS.TerrasStoppingTime.shape_realized_step
#print axioms RNS.TerrasStoppingTime.terras_values_step
#print axioms RNS.TerrasStoppingTime.coeff_stop_coset_step
#print axioms RNS.TerrasStoppingTime.coeff_stop_le_stop_step
