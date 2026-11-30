/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.SmallCycles.Conclusions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.GroupWithZero.Defs

/-!
# Proofs for SmallCycles

Status: built clean on GitHub, 2026-11-30; `#print axioms` shows only the standard
axioms. Conditional on the named outside hypothesis `EllisonWeak`.

`no_small_cycles_step` takes `CollatzHub`'s `syr_landing` as a named hypothesis.
1. A cycle of `m` steps with `u` odd steps gives `(2^m − 3^u) · x = offset`.
2. The offset is at most `2^(m−u) · (3^u − 2^u)` (`offset_bound`, by induction).
3. `m ≤ ⌈log2 x⌉` gives `2^(m−1) < x`. Together:
   `2^u · (2^m − 3^u) + 2 · 2^u < 2 · 3^u`.
4. That forces `2^m < 2 · 3^u`, hence `m ≤ 2u`. For `m ≥ 12` outside Ellison's
   exceptions, `EllisonWeak` gives `2^u · 9^m < 2 · 10^m`, against
   `2 · 10^m ≤ 9^m · 2^u` (`ten_nine_two`). The other `m` are at most 27, so `u` is
   at most 27, and a finite check leaves only `m = 8, u = 5`, whose window is
   `x = 129`, not a cycle.
-/

namespace RNS.SmallCycles

open RNS.CollatzHub

private theorem tOdd_le (x n : Nat) : tOdd x n ≤ n := by
  induction n generalizing x with
  | zero => simp [tOdd]
  | succ n ih =>
    have := ih (syr x)
    show (if x % 2 = 1 then 1 else 0) + tOdd (syr x) n ≤ n + 1
    split <;> omega

/-- The offset is at most `2^(n−u) · (3^u − 2^u)`, multiplied out by `2^u`. -/
private theorem offset_bound (x n : Nat) :
    2 ^ tOdd x n * syrOffset x n + 2 ^ n * 2 ^ tOdd x n ≤ 2 ^ n * 3 ^ tOdd x n := by
  induction n generalizing x with
  | zero => simp [tOdd, syrOffset]
  | succ n ih =>
    have h := ih (syr x)
    have hle := tOdd_le (syr x) n
    by_cases hodd : x % 2 = 1
    · have e1 : tOdd x (n + 1) = tOdd (syr x) n + 1 := by
        show (if x % 2 = 1 then 1 else 0) + tOdd (syr x) n = _
        split_ifs <;> omega
      have e2 : syrOffset x (n + 1) = 3 ^ tOdd (syr x) n + 2 * syrOffset (syr x) n := by
        show (if x % 2 = 1 then 3 ^ tOdd (syr x) n else 0) + 2 * syrOffset (syr x) n = _
        split_ifs <;> omega
      rw [e1, e2]
      have hpow : 2 ^ tOdd (syr x) n ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hle
      have hAB : 2 ^ tOdd (syr x) n * 3 ^ tOdd (syr x) n ≤ 2 ^ n * 3 ^ tOdd (syr x) n :=
        Nat.mul_le_mul_right _ hpow
      have expand :
          2 ^ (tOdd (syr x) n + 1) * (3 ^ tOdd (syr x) n + 2 * syrOffset (syr x) n)
            + 2 ^ (n + 1) * 2 ^ (tOdd (syr x) n + 1)
          = 2 * (2 ^ tOdd (syr x) n * 3 ^ tOdd (syr x) n)
            + 4 * (2 ^ tOdd (syr x) n * syrOffset (syr x) n
              + 2 ^ n * 2 ^ tOdd (syr x) n) := by ring
      have rhs : 2 ^ (n + 1) * 3 ^ (tOdd (syr x) n + 1)
          = 6 * (2 ^ n * 3 ^ tOdd (syr x) n) := by ring
      rw [expand, rhs]
      omega
    · have e1 : tOdd x (n + 1) = tOdd (syr x) n := by
        show (if x % 2 = 1 then 1 else 0) + tOdd (syr x) n = _
        split_ifs <;> omega
      have e2 : syrOffset x (n + 1) = 2 * syrOffset (syr x) n := by
        show (if x % 2 = 1 then 3 ^ tOdd (syr x) n else 0) + 2 * syrOffset (syr x) n = _
        split_ifs <;> omega
      rw [e1, e2]
      have expand :
          2 ^ tOdd (syr x) n * (2 * syrOffset (syr x) n) + 2 ^ (n + 1) * 2 ^ tOdd (syr x) n
          = 2 * (2 ^ tOdd (syr x) n * syrOffset (syr x) n + 2 ^ n * 2 ^ tOdd (syr x) n) := by
        ring
      have rhs : 2 ^ (n + 1) * 3 ^ tOdd (syr x) n = 2 * (2 ^ n * 3 ^ tOdd (syr x) n) := by
        ring
      rw [expand, rhs]
      omega

/-- `2 · 100^u ≤ 162^u` from `u = 2` on. -/
private theorem two_hundred (k : Nat) : 2 * 100 ^ (k + 2) ≤ 162 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have e1 : 2 * 100 ^ (k + 1 + 2) = (2 * 100 ^ (k + 2)) * 100 := by ring
    have e2 : 162 ^ (k + 1 + 2) = 162 ^ (k + 2) * 162 := by ring
    rw [e1, e2]
    have : (2 * 100 ^ (k + 2)) * 100 ≤ 162 ^ (k + 2) * 100 := Nat.mul_le_mul_right _ ih
    have : 162 ^ (k + 2) * 100 ≤ 162 ^ (k + 2) * 162 := Nat.mul_le_mul_left _ (by norm_num)
    omega

/-- `2 · 10^m ≤ 9^m · 2^u` whenever `2 ≤ u` and `m ≤ 2u`. -/
private theorem ten_nine_two (u m : Nat) (hu : 2 ≤ u) (hm : m ≤ 2 * u) :
    2 * 10 ^ m ≤ 9 ^ m * 2 ^ u := by
  obtain ⟨k, rfl⟩ : ∃ k, u = k + 2 := ⟨u - 2, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, 2 * (k + 2) = m + j := ⟨2 * (k + 2) - m, by omega⟩
  have h1 : 10 ^ m * 9 ^ (2 * (k + 2)) ≤ 10 ^ (2 * (k + 2)) * 9 ^ m := by
    rw [hj, pow_add, pow_add]
    have : 9 ^ j ≤ 10 ^ j := Nat.pow_le_pow_left (by norm_num) j
    calc 10 ^ m * (9 ^ m * 9 ^ j) = (10 ^ m * 9 ^ m) * 9 ^ j := by ring
      _ ≤ (10 ^ m * 9 ^ m) * 10 ^ j := Nat.mul_le_mul_left _ this
      _ = 10 ^ m * 10 ^ j * 9 ^ m := by ring
  have h2 := two_hundred k
  have e100 : (100 : Nat) ^ (k + 2) = 10 ^ (2 * (k + 2)) := by
    rw [pow_mul]; norm_num
  have e81 : (9 : Nat) ^ (2 * (k + 2)) = 81 ^ (k + 2) := by
    rw [pow_mul]; norm_num
  have e162 : (162 : Nat) ^ (k + 2) = 81 ^ (k + 2) * 2 ^ (k + 2) := by
    rw [show (162 : Nat) = 81 * 2 by norm_num, mul_pow]
  rw [e81] at h1
  rw [e100, e162] at h2
  have key : (2 * 10 ^ m) * 81 ^ (k + 2) ≤ (9 ^ m * 2 ^ (k + 2)) * 81 ^ (k + 2) := by
    calc (2 * 10 ^ m) * 81 ^ (k + 2) = 2 * (10 ^ m * 81 ^ (k + 2)) := by ring
      _ ≤ 2 * (10 ^ (2 * (k + 2)) * 9 ^ m) := Nat.mul_le_mul_left _ h1
      _ = (2 * 10 ^ (2 * (k + 2))) * 9 ^ m := by ring
      _ ≤ (81 ^ (k + 2) * 2 ^ (k + 2)) * 9 ^ m := Nat.mul_le_mul_right _ h2
      _ = (9 ^ m * 2 ^ (k + 2)) * 81 ^ (k + 2) := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- The finite part: for `m, u < 28`, only `m = 8, u = 5` passes the inequality. -/
private theorem finite_part : ∀ m ∈ List.range 28, ∀ u ∈ List.range 28,
    (3 ^ u < 2 ^ m ∧ 2 ^ m < 2 * 3 ^ u ∧ 2 ^ u * (2 ^ m - 3 ^ u) + 2 * 2 ^ u < 2 * 3 ^ u) →
      m = 8 ∧ u = 5 := by
  decide +kernel

private theorem not_cycle_129 : syr^[8] 129 ≠ 129 := by decide +kernel

theorem no_small_cycles_step (hland : syr_landing) : no_small_cycles := by
  unfold no_small_cycles
  intro hE x m hm hlog hcyc
  -- size: 2^(m-1) < x
  have hsize : 2 ^ (m - 1) < x :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
  have hP : 2 ^ m = 2 ^ (m - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  -- the cycle equation and the offset bound
  have hl := hland m x
  rw [hcyc] at hl
  have hb := offset_bound x m
  generalize tOdd x m = u at hl hb
  generalize syrOffset x m = O at hl hb
  -- 3^u < 2^m
  have hQodd : 3 ^ u % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have hQP : 3 ^ u < 2 ^ m := by
    rcases Nat.lt_or_ge (3 ^ u) (2 ^ m) with h | h
    · exact h
    · exfalso
      have hne : 3 ^ u ≠ 2 ^ m := by omega
      have hlt : 2 ^ m < 3 ^ u := lt_of_le_of_ne h (fun e => hne e.symm)
      have hx : 0 < x := by omega
      have : 2 ^ m * x < 3 ^ u * x := mul_lt_mul_of_pos_right hlt hx
      omega
  -- (2^m - 3^u) * x = O
  have hgx : (2 ^ m - 3 ^ u) * x = O := by
    rw [Nat.sub_mul]; omega
  have hg : 0 < 2 ^ m - 3 ^ u := by omega
  generalize hgdef : 2 ^ m - 3 ^ u = g at hgx hg
  -- 2^m * g < 2 * O
  have h1 : 2 ^ m * g < 2 * O := by
    have := mul_lt_mul_of_pos_right hsize hg
    calc 2 ^ m * g = 2 * (2 ^ (m - 1) * g) := by
          rw [hP]; ring
      _ < 2 * (x * g) := by omega
      _ = 2 * O := by rw [mul_comm x, hgx]
  have hA : 0 < 2 ^ u := by positivity
  have h2 : 2 ^ u * (2 ^ m * g) < 2 ^ u * (2 * O) :=
    mul_lt_mul_of_pos_left h1 hA
  -- the key inequality  2^u * g + 2 * 2^u < 2 * 3^u
  have hK : 2 ^ u * g + 2 * 2 ^ u < 2 * 3 ^ u := by
    have : 2 ^ m * (2 ^ u * g + 2 * 2 ^ u) < 2 ^ m * (2 * 3 ^ u) := by
      calc 2 ^ m * (2 ^ u * g + 2 * 2 ^ u)
          = 2 ^ u * (2 ^ m * g) + 2 * (2 ^ m * 2 ^ u) := by ring
        _ < 2 * (2 ^ u * O) + 2 * (2 ^ m * 2 ^ u) := by
          have e : 2 ^ u * (2 * O) = 2 * (2 ^ u * O) := by ring
          omega
        _ ≤ 2 * (2 ^ m * 3 ^ u) := by omega
        _ = 2 ^ m * (2 * 3 ^ u) := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  -- u is at least 1
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · subst h0; simp only [pow_zero] at hK; omega
    · exact h0
  have hA2 : 2 ≤ 2 ^ u := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu1
  -- 2^m < 2 * 3^u
  have hP2 : 2 ^ m < 2 * 3 ^ u := by
    by_contra hcon
    have hgQ : 3 ^ u ≤ g := by omega
    have e1 : 2 ^ u * 3 ^ u ≤ 2 ^ u * g := Nat.mul_le_mul_left _ hgQ
    have e2 : 2 * 3 ^ u ≤ 2 ^ u * 3 ^ u := Nat.mul_le_mul_right _ hA2
    omega
  by_cases hbig : 12 ≤ m ∧ m ≠ 13 ∧ m ≠ 14 ∧ m ≠ 16 ∧ m ≠ 19 ∧ m ≠ 27
  · obtain ⟨h12, h13, h14, h16, h19, h27⟩ := hbig
    have hE' := hE m u h12 h13 h14 h16 h19 h27 hQP
    rw [hgdef] at hE'
    -- m ≤ 2u
    have hm2 : m ≤ 2 * u := by
      have h34 : 3 ^ u < 4 ^ u := Nat.pow_lt_pow_left (by norm_num) (by omega)
      have e4 : (4 : Nat) ^ u = 2 ^ (2 * u) := by rw [pow_mul]; norm_num
      by_contra hc
      have : 2 ^ (2 * u + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e : 2 ^ (2 * u + 1) = 2 * 2 ^ (2 * u) := by ring
      omega
    have hu2 : 2 ≤ u := by omega
    have hT := ten_nine_two u m hu2 hm2
    -- 2^u * 18^m < 2^u * 10^m * g < 10^m * 2 * 3^u < 2 * 10^m * 2^m
    have e18 : (18 : Nat) ^ m = 9 ^ m * 2 ^ m := by
      rw [show (18 : Nat) = 9 * 2 by norm_num, mul_pow]
    have s1 : 2 ^ u * 18 ^ m < 2 ^ u * (10 ^ m * g) :=
      mul_lt_mul_of_pos_left hE' hA
    have s2 : 10 ^ m * (2 ^ u * g) < 10 ^ m * (2 * 3 ^ u) :=
      mul_lt_mul_of_pos_left (by omega) (by positivity)
    have s3 : 10 ^ m * (2 * 3 ^ u) < 10 ^ m * (2 * 2 ^ m) :=
      mul_lt_mul_of_pos_left (by omega) (by positivity)
    have chain : (2 ^ u * 9 ^ m) * 2 ^ m < (2 * 10 ^ m) * 2 ^ m := by
      calc (2 ^ u * 9 ^ m) * 2 ^ m = 2 ^ u * 18 ^ m := by rw [e18]; ring
        _ < 2 ^ u * (10 ^ m * g) := s1
        _ = 10 ^ m * (2 ^ u * g) := by ring
        _ < 10 ^ m * (2 * 3 ^ u) := s2
        _ < 10 ^ m * (2 * 2 ^ m) := s3
        _ = (2 * 10 ^ m) * 2 ^ m := by ring
    have hlt := Nat.lt_of_mul_lt_mul_right chain
    have : 9 ^ m * 2 ^ u = 2 ^ u * 9 ^ m := by ring
    omega
  · -- small or exceptional m: m ≤ 27, so u ≤ 27, and the finite check applies
    have hm27 : m < 28 := by omega
    have hu27 : u < 28 := by
      by_contra hc
      have : 3 ^ 28 ≤ 3 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ m ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : (2 : Nat) ^ 27 < 3 ^ 28 := by norm_num
      omega
    obtain ⟨rfl, rfl⟩ := finite_part m (List.mem_range.mpr hm27) u (List.mem_range.mpr hu27)
      ⟨hQP, hP2, by rw [hgdef]; exact hK⟩
    -- window: 2^7 < x and 13 x = O with 32 O + 8192 ≤ 62208, so x = 129
    have hg13 : g = 13 := by norm_num at hgdef; omega
    have hb' : 32 * O + 8192 ≤ 62208 := by norm_num at hb; omega
    have hs' : 128 < x := by norm_num at hsize; omega
    subst hg13
    have hx : x = 129 := by omega
    subst hx
    exact not_cycle_129 hcyc

end RNS.SmallCycles

#print axioms RNS.SmallCycles.no_small_cycles_step
