/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.CollatzLaws.Conclusions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Function.Iterate

/-!
# Proofs for CollatzLaws

Status: complete, built on GitHub with the standard axioms only (2026-11-30).

* `same_quotient_step` (from `syr_carry` and `ending_decides`): the key fact is that a
  start below `2^k` lands below `3^(odd steps)` after `k` steps (`below_window`), by
  induction on `k`: an odd step sends a start below `2^(k+1)` to one below `3 · 2^k`,
  which the carry law splits into a part below `2^k` and at most two more copies of
  `3^(odd steps)`.
* `pioneer_peaks_holds`: once two paths share a value they share their future, so each
  pioneer's peak lies on the other's path and neither peak exceeds the other; equal
  peaks make the smaller pioneer the pioneer of both.
* `three_pow_period_holds`: squaring `1 + 2^(j+3) · c` gives `1 + 2^(j+4) · (…)`.
* `run_periodic_step` (from `syr_carry`): the two tops differ by a multiple of `2^(j+3)`,
  and adding `2^i` times an even number does not change the parity after `i` steps.
-/

namespace RNS.CollatzLaws

open RNS.CollatzHub

private theorem tOdd_succ' (x n : Nat) :
    tOdd x (n + 1) = (if x % 2 = 1 then 1 else 0) + tOdd (syr x) n := rfl

private theorem iter_succ (x n : Nat) : syr^[n + 1] x = syr^[n] (syr x) := rfl

/-- A start below `2^k` lands below `3^(odd steps)` after `k` steps. -/
private theorem below_window (hcarry : syr_carry) (hend : ending_decides) :
    ∀ k r : Nat, r < 2 ^ k → syr^[k] r < 3 ^ tOdd r k := by
  intro k
  induction k with
  | zero =>
    intro r hr
    have : r = 0 := by simpa using hr
    subst this
    show (0 : Nat) < 3 ^ 0
    norm_num
  | succ k ih =>
    intro r hr
    rw [iter_succ, tOdd_succ']
    have hk : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have hpos : 0 < 2 ^ k := by positivity
    by_cases hodd : r % 2 = 1
    · rw [ite_eq_left hodd]
      -- the next number s is below 3 * 2^k; split it as s' + 2^k * q with q ≤ 2
      have hs : syr r = (3 * r + 1) / 2 := by
        unfold syr; split <;> omega
      have hs3 : syr r < 2 ^ k * 3 := by rw [hs]; omega
      set s := syr r with hsdef
      have hq : s / 2 ^ k < 3 := Nat.div_lt_of_lt_mul hs3
      have hsplit : s = s % 2 ^ k + 2 ^ k * (s / 2 ^ k) := (Nat.mod_add_div s (2 ^ k)).symm
      have hlow : s % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
      have hc := hcarry k (s % 2 ^ k) (s / 2 ^ k)
      have he := hend k (s % 2 ^ k) k (s / 2 ^ k) le_rfl
      rw [← hsplit] at hc he
      have hih := ih (s % 2 ^ k) hlow
      rw [hc, he]
      have h3 : 3 ^ tOdd (s % 2 ^ k) k * (s / 2 ^ k) ≤ 3 ^ tOdd (s % 2 ^ k) k * 2 :=
        Nat.mul_le_mul_left _ (by omega)
      have e : 3 ^ (1 + tOdd (s % 2 ^ k) k) = 3 ^ tOdd (s % 2 ^ k) k * 3 := by ring
      rw [e]
      omega
    · rw [ite_eq_right hodd, Nat.zero_add]
      have hs : syr r = r / 2 := by
        unfold syr; split <;> omega
      have hlt : syr r < 2 ^ k := by rw [hs]; omega
      exact ih (syr r) hlt

theorem same_quotient_step (hcarry : syr_carry) (hend : ending_decides) :
    same_quotient := by
  unfold same_quotient
  intro x k
  have hsplit : x = x % 2 ^ k + 2 ^ k * (x / 2 ^ k) := (Nat.mod_add_div x (2 ^ k)).symm
  have hpos : 0 < 2 ^ k := by positivity
  have hc := hcarry k (x % 2 ^ k) (x / 2 ^ k)
  have he := hend k (x % 2 ^ k) k (x / 2 ^ k) le_rfl
  rw [← hsplit] at hc he
  rw [hc, he]
  have hlow := below_window hcarry hend k (x % 2 ^ k) (Nat.mod_lt _ hpos)
  have h3 : 0 < 3 ^ tOdd (x % 2 ^ k) k := by positivity
  rw [Nat.add_mul_div_left _ _ h3, Nat.div_eq_of_lt hlow, Nat.zero_add]

theorem pioneer_peaks_holds : pioneer_peaks := by
  unfold pioneer_peaks IsPioneer IsPeak
  rintro a b Pa Pb v ⟨⟨_, hPa⟩, hmina⟩ ⟨⟨_, hPb⟩, hminb⟩ ⟨s, i, hsi, hsv, hia⟩ ⟨t, j, htj, htv, hjb⟩
  -- after the shared value, both paths agree
  have fa : ∀ n, syr^[n + s] a = syr^[n] v := by
    intro n; rw [Function.iterate_add_apply, hsv]
  have fb : ∀ n, syr^[n + t] b = syr^[n] v := by
    intro n; rw [Function.iterate_add_apply, htv]
  have ea : syr^[i - s] v = Pa := by
    rw [← fa, Nat.sub_add_cancel hsi]; exact hia
  have eb : syr^[j - t] v = Pb := by
    rw [← fb, Nat.sub_add_cancel htj]; exact hjb
  -- each peak lies on the other's path
  have h1 : Pa ≤ Pb := by
    have := hPb (i - s + t); rw [fb, ea] at this; exact this
  have h2 : Pb ≤ Pa := by
    have := hPa (j - t + s); rw [fa, eb] at this; exact this
  have hP : Pa = Pb := le_antisymm h1 h2
  subst hP
  -- equal peaks: the smaller of a and b would be the pioneer of both
  have peakA : IsPeak a Pa := ⟨⟨i, hia⟩, hPa⟩
  have peakB : IsPeak b Pa := ⟨⟨j, hjb⟩, hPb⟩
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd peakA (hminb a hab)
  · exact hab
  · exact absurd peakB (hmina b hab)

theorem three_pow_period_holds : three_pow_period := by
  unfold three_pow_period
  have key : ∀ j : Nat, ∃ c : Nat, 3 ^ 2 ^ (j + 1) = 1 + 2 ^ (j + 3) * c := by
    intro j
    induction j with
    | zero => exact ⟨1, by norm_num⟩
    | succ j ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + 2 ^ (j + 2) * c ^ 2, ?_⟩
      have e : 3 ^ 2 ^ (j + 1 + 1) = (3 ^ 2 ^ (j + 1)) ^ 2 := by
        rw [pow_succ 2 (j + 1), pow_mul]
      rw [e, hc]
      ring
  intro j
  obtain ⟨c, hc⟩ := key j
  rw [hc, Nat.add_mul_mod_self_left]
  have : 1 < 2 ^ (j + 3) := Nat.one_lt_two_pow (by omega)
  exact Nat.mod_eq_of_lt this

theorem run_periodic_step (hcarry : syr_carry) : run_periodic := by
  unfold run_periodic
  intro m d j i hi
  obtain ⟨c, hc⟩ : ∃ c : Nat, 3 ^ 2 ^ (j + 1) = 1 + 2 ^ (j + 3) * c := by
    have h := three_pow_period_holds j
    refine ⟨3 ^ 2 ^ (j + 1) / 2 ^ (j + 3), ?_⟩
    have := Nat.mod_add_div (3 ^ 2 ^ (j + 1)) (2 ^ (j + 3))
    omega
  -- the second top is the first plus 2^(j+3) * q
  have htop : 3 ^ (d + 2 ^ (j + 1)) * m - 1 = (3 ^ d * m - 1) + 2 ^ (j + 3) * (3 ^ d * m * c) := by
    have e : 3 ^ (d + 2 ^ (j + 1)) * m = 3 ^ d * m + 2 ^ (j + 3) * (3 ^ d * m * c) := by
      rw [pow_add 3 d (2 ^ (j + 1)), hc]; ring
    rw [e]
    rcases Nat.eq_zero_or_pos (3 ^ d * m) with h0 | h0
    · rw [h0]; simp
    · omega
  -- write 2^(j+3) = 2^i * 2^(j+3-i), with j + 3 - i at least 1
  obtain ⟨e, he⟩ : ∃ e, j + 3 = i + (e + 1) := ⟨j + 2 - i, by omega⟩
  have hc2 := hcarry i (3 ^ d * m - 1) (2 ^ (e + 1) * (3 ^ d * m * c))
  have hsplit : 2 ^ (j + 3) * (3 ^ d * m * c) = 2 ^ i * (2 ^ (e + 1) * (3 ^ d * m * c)) := by
    rw [he, pow_add]; ring
  rw [htop, hsplit, hc2]
  have heven : 3 ^ tOdd (3 ^ d * m - 1) i * (2 ^ (e + 1) * (3 ^ d * m * c)) =
      2 * (3 ^ tOdd (3 ^ d * m - 1) i * (2 ^ e * (3 ^ d * m * c))) := by ring
  rw [heven]
  omega

end RNS.CollatzLaws

#print axioms RNS.CollatzLaws.same_quotient_step
#print axioms RNS.CollatzLaws.pioneer_peaks_holds
#print axioms RNS.CollatzLaws.three_pow_period_holds
#print axioms RNS.CollatzLaws.run_periodic_step
