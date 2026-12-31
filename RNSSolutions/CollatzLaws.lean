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
import Mathlib.NumberTheory.Multiplicity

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
* `ternary_zeros_two_pow_holds` (added 2026-12-27): the 3-count of (2^e + 2)/3 equals the
  3-count of e − 1.
* `ladder_remainders_holds` (added 2026-12-31): three times a rung plus one is `4^i` times a
  fixed number with no factor 3, and by lifting the exponent `4^d − 1` has one more factor 3
  than `d`, so the first `3^j` rungs have `3^j` different remainders.
-/

namespace RNS.CollatzLaws

open RNS.CollatzHub

/-- **Routine.** The odd-step count over n + 1 steps is (1 if the start is odd) plus the count over
n steps from the next number. -/
private theorem tOdd_succ' (x n : Nat) :
    tOdd x (n + 1) = (if x % 2 = 1 then 1 else 0) + tOdd (syr x) n := rfl

/-- **Routine.** n + 1 steps from x are n steps from the next number. -/
private theorem iter_succ (x n : Nat) : syr^[n + 1] x = syr^[n] (syr x) :=
  -- Not a definitional unfolding since Lean v4.38 (iterates now unfold from the outside).
  Function.iterate_succ_apply syr n x

/-- **Key.**

A start below `2^k` lands below `3^(odd steps)` after `k` steps. -/
private theorem below_window (hcarry : syr_carry) (hend : ending_decides) :
    ∀ k r : Nat, r < 2 ^ k → syr^[k] r < 3 ^ tOdd r k := by
  -- Build up the number of steps k.
  intro k
  induction k with
  -- With no steps, a start below 1 is 0, and 0 < 1.
  | zero =>
    intro r hr
    have : r = 0 := by simpa using hr
    subst this
    show (0 : Nat) < 3 ^ 0
    norm_num
  | succ k ih =>
    -- One more step: take a start r below 2^(k + 1).
    intro r hr
    -- Split off the first step.
    rw [iter_succ, tOdd_succ']
    -- 2^(k + 1) = 2 × 2^k, and 2^k is positive.
    have hk : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have hpos : 0 < 2 ^ k := by positivity
    -- Two cases on the first step.
    by_cases hodd : r % 2 = 1
    · rw [ite_eq_left hodd]
      -- the next number s is below 3 * 2^k; split it as s' + 2^k * q with q ≤ 2
      -- An odd step sends r to (3r + 1)/2,
      have hs : syr r = (3 * r + 1) / 2 := by
        unfold syr; split <;> omega
      -- which is below 3 × 2^k.
      have hs3 : syr r < 2 ^ k * 3 := by rw [hs]; omega
      set s := syr r with hsdef
      -- So its top part (dividing by 2^k) is at most 2.
      have hq : s / 2 ^ k < 3 := Nat.div_lt_of_lt_mul hs3
      -- Split s into low part (below 2^k) and top part.
      have hsplit : s = s % 2 ^ k + 2 ^ k * (s / 2 ^ k) := (Nat.mod_add_div s (2 ^ k)).symm
      have hlow : s % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
      -- CollatzHub's carry law: after k steps the top part is multiplied by 3^(odd steps of the low
      -- part);
      have hc := hcarry k (s % 2 ^ k) (s / 2 ^ k)
      -- and the low part alone decides the odd steps.
      have he := hend k (s % 2 ^ k) k (s / 2 ^ k) le_rfl
      rw [← hsplit] at hc he
      -- By induction, the low part lands below 3^(its odd steps).
      have hih := ih (s % 2 ^ k) hlow
      rw [hc, he]
      -- The top part is at most 2,
      have h3 : 3 ^ tOdd (s % 2 ^ k) k * (s / 2 ^ k) ≤ 3 ^ tOdd (s % 2 ^ k) k * 2 :=
        Nat.mul_le_mul_left _ (by omega)
      -- and 3^(1 + odd steps) = 3 × 3^(odd steps),
      have e : 3 ^ (1 + tOdd (s % 2 ^ k) k) = 3 ^ tOdd (s % 2 ^ k) k * 3 := by ring
      rw [e]
      -- so the total is below 3^(1 + odd steps).
      omega
    -- An even step sends r to r/2,
    · rw [ite_eq_right hodd, Nat.zero_add]
      have hs : syr r = r / 2 := by
        unfold syr; split <;> omega
      -- which is below 2^k,
      have hlt : syr r < 2 ^ k := by rw [hs]; omega
      -- and induction finishes it.
      exact ih (syr r) hlt

/-- The claim `same_quotient`, from CollatzHub's carry law (`syr_carry`) and `ending_decides`. -/
theorem same_quotient_step (hcarry : syr_carry) (hend : ending_decides) :
    same_quotient := by
  unfold same_quotient
  -- Take a start x and a number of steps k.
  intro x k
  -- Split x into low part (below 2^k) and top part (x / 2^k).
  have hsplit : x = x % 2 ^ k + 2 ^ k * (x / 2 ^ k) := (Nat.mod_add_div x (2 ^ k)).symm
  have hpos : 0 < 2 ^ k := by positivity
  -- After k steps: (low part's landing point) + 3^(odd steps) × (top part),
  have hc := hcarry k (x % 2 ^ k) (x / 2 ^ k)
  -- with the odd steps decided by the low part.
  have he := hend k (x % 2 ^ k) k (x / 2 ^ k) le_rfl
  rw [← hsplit] at hc he
  rw [hc, he]
  -- The low part's landing point is below 3^(odd steps) (lemma above),
  have hlow := below_window hcarry hend k (x % 2 ^ k) (Nat.mod_lt _ hpos)
  -- so dividing by 3^(odd steps) leaves exactly the top part.
  have h3 : 0 < 3 ^ tOdd (x % 2 ^ k) k := by positivity
  rw [Nat.add_mul_div_left _ _ h3, Nat.div_eq_of_lt hlow, Nat.zero_add]

/-- The claim `pioneer_peaks`. -/
theorem pioneer_peaks_holds : pioneer_peaks := by
  unfold pioneer_peaks IsPioneer IsPeak
  -- Take pioneers a, b with peaks Pa, Pb, and a common value v reached on both climbs.
  rintro a b Pa Pb v ⟨⟨_, hPa⟩, hmina⟩ ⟨⟨_, hPb⟩, hminb⟩ ⟨s, i, hsi, hsv, hia⟩ ⟨t, j, htj, htv, hjb⟩
  -- after the shared value, both paths agree
  have fa : ∀ n, syr^[n + s] a = syr^[n] v := by
    intro n; rw [Function.iterate_add_apply, hsv]
  have fb : ∀ n, syr^[n + t] b = syr^[n] v := by
    intro n; rw [Function.iterate_add_apply, htv]
  -- v climbs to Pa after i − s more steps,
  have ea : syr^[i - s] v = Pa := by
    rw [← fa, Nat.sub_add_cancel hsi]; exact hia
  -- and to Pb after j − t more steps.
  have eb : syr^[j - t] v = Pb := by
    rw [← fb, Nat.sub_add_cancel htj]; exact hjb
  -- each peak lies on the other's path
  have h1 : Pa ≤ Pb := by
    -- Pa is reached from b too, so it is at most b's peak.
    have := hPb (i - s + t); rw [fb, ea] at this; exact this
  have h2 : Pb ≤ Pa := by
    -- Likewise Pb is at most Pa.
    have := hPa (j - t + s); rw [fa, eb] at this; exact this
  -- So the peaks are equal.
  have hP : Pa = Pb := le_antisymm h1 h2
  subst hP
  -- equal peaks: the smaller of a and b would be the pioneer of both
  -- a and b both reach that peak.
  have peakA : IsPeak a Pa := ⟨⟨i, hia⟩, hPa⟩
  have peakB : IsPeak b Pa := ⟨⟨j, hjb⟩, hPb⟩
  -- If a < b, then b was not the smallest number with that peak; if b < a, likewise for a.
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd peakA (hminb a hab)
  · exact hab
  · exact absurd peakB (hmina b hab)

/-- The claim `three_pow_period`. -/
theorem three_pow_period_holds : three_pow_period := by
  unfold three_pow_period
  -- Show 3^(2^(j + 1)) = 1 + 2^(j + 3) × c for some whole number c, by building up j.
  have key : ∀ j : Nat, ∃ c : Nat, 3 ^ 2 ^ (j + 1) = 1 + 2 ^ (j + 3) * c := by
    intro j
    induction j with
    -- j = 0: 3² = 9 = 1 + 8.
    | zero => exact ⟨1, by norm_num⟩
    -- From j to j + 1: square both sides.
    | succ j ih =>
      obtain ⟨c, hc⟩ := ih
      -- (1 + 2^(j+3) c)² = 1 + 2^(j+4) (c + 2^(j+2) c²).
      refine ⟨c + 2 ^ (j + 2) * c ^ 2, ?_⟩
      have e : 3 ^ 2 ^ (j + 1 + 1) = (3 ^ 2 ^ (j + 1)) ^ 2 := by
        rw [pow_succ 2 (j + 1), pow_mul]
      rw [e, hc]
      ring
  -- So the remainder is 1 (and 1 is below 2^(j + 3)).
  intro j
  obtain ⟨c, hc⟩ := key j
  rw [hc, Nat.add_mul_mod_self_left]
  have : 1 < 2 ^ (j + 3) := Nat.one_lt_two_pow (by omega)
  exact Nat.mod_eq_of_lt this

/-- The claim `run_periodic`, from CollatzHub's carry law (`syr_carry`). -/
theorem run_periodic_step (hcarry : syr_carry) : run_periodic := by
  unfold run_periodic
  -- Take m, d, j and a step number i below j + 3.
  intro m d j i hi
  -- Write 3^(2^(j + 1)) = 1 + 2^(j + 3) × c (claim above).
  obtain ⟨c, hc⟩ : ∃ c : Nat, 3 ^ 2 ^ (j + 1) = 1 + 2 ^ (j + 3) * c := by
    have h := three_pow_period_holds j
    refine ⟨3 ^ 2 ^ (j + 1) / 2 ^ (j + 3), ?_⟩
    have := Nat.mod_add_div (3 ^ 2 ^ (j + 1)) (2 ^ (j + 3))
    omega
  -- the second top is the first plus 2^(j+3) * q
  have htop : 3 ^ (d + 2 ^ (j + 1)) * m - 1 = (3 ^ d * m - 1) + 2 ^ (j + 3) * (3 ^ d * m * c) := by
    -- Expand 3^(d + 2^(j+1)) m with the identity above.
    have e : 3 ^ (d + 2 ^ (j + 1)) * m = 3 ^ d * m + 2 ^ (j + 3) * (3 ^ d * m * c) := by
      rw [pow_add 3 d (2 ^ (j + 1)), hc]; ring
    rw [e]
    -- If 3^d m is 0 both sides are 0; otherwise subtract 1 from both.
    rcases Nat.eq_zero_or_pos (3 ^ d * m) with h0 | h0
    · rw [h0]; simp
    · omega
  -- write 2^(j+3) = 2^i * 2^(j+3-i), with j + 3 - i at least 1
  obtain ⟨e, he⟩ : ∃ e, j + 3 = i + (e + 1) := ⟨j + 2 - i, by omega⟩
  -- Carry law after i steps: the extra part is multiplied by 3^(odd steps).
  have hc2 := hcarry i (3 ^ d * m - 1) (2 ^ (e + 1) * (3 ^ d * m * c))
  -- Rewrite 2^(j + 3) × (...) as 2^i × (2^(e + 1) × (...)).
  have hsplit : 2 ^ (j + 3) * (3 ^ d * m * c) = 2 ^ i * (2 ^ (e + 1) * (3 ^ d * m * c)) := by
    rw [he, pow_add]; ring
  -- So the i-th number of the second run is the i-th of the first plus 3^(...) × (an even number).
  rw [htop, hsplit, hc2]
  -- That extra amount is even,
  have heven : 3 ^ tOdd (3 ^ d * m - 1) i * (2 ^ (e + 1) * (3 ^ d * m * c)) =
      2 * (3 ^ tOdd (3 ^ d * m - 1) i * (2 ^ e * (3 ^ d * m * c))) := by ring
  rw [heven]
  -- so both have the same parity.
  omega

/-- The claim `ternary_zeros_two_pow`. Write `e = k + 1` with `k` odd. Then
`2^e + 2 = 2 · (2^k + 1^k)`; the factor 2 has no 3 in it, and by lifting the
exponent (3 divides 2 + 1, and `k` is odd) `2^k + 1^k` has as many factors 3 as
`2 + 1 = 3` has, plus as many as `k` has. -/
theorem ternary_zeros_two_pow_holds : ternary_zeros_two_pow := by
  intro e he he2
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  -- k = e − 1 is odd.
  have hk : Odd k := by
    obtain ⟨r, hr⟩ := he
    exact ⟨r - 1, by omega⟩
  -- 2^(k+1) + 2 = 2 · (2^k + 1^k).
  have h2 : 2 ^ (k + 1) + 2 = 2 * (2 ^ k + 1 ^ k) := by
    rw [one_pow, pow_succ]
    ring
  rw [h2, Nat.multiplicity_mul (p := 3) (by norm_num) (by positivity),
    multiplicity_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2),
    Nat.multiplicity_pow_add_pow (p := 3) ⟨1, rfl⟩ (by norm_num : 3 ∣ 2 + 1)
      (by norm_num : ¬ 3 ∣ 2) hk,
    show (2 + 1 : Nat) = 3 from rfl, Nat.Prime.multiplicity_self, Nat.add_sub_cancel]
  omega

/-- **Routine.** The rungs of the ladder `x ↦ 4x + 1` in closed form: three times a rung, plus
one, is `4^i` times (three times the start, plus one). -/
private theorem ladder_closed (u i : Nat) :
    3 * (fun x : Nat => 4 * x + 1)^[i] u + 1 = 4 ^ i * (3 * u + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    -- r is the rung before; one more rung is 4r + 1.
    generalize (fun x : Nat => 4 * x + 1)^[i] u = r at ih ⊢
    show 3 * (4 * r + 1) + 1 = 4 ^ (i + 1) * (3 * u + 1)
    calc 3 * (4 * r + 1) + 1 = 4 * (3 * r + 1) := by ring
      _ = 4 * (4 ^ i * (3 * u + 1)) := by rw [ih]
      _ = 4 ^ (i + 1) * (3 * u + 1) := by rw [pow_succ]; ring

/-- **Key.** If `3^(j+1)` divides `4^d − 1` with `d` not zero, then `3^j` divides `d`: by lifting
the exponent, `4^d − 1` has exactly one more factor 3 than `d` has. -/
private theorem three_pow_dvd_of_four_pow (j d : Nat) (hd : d ≠ 0)
    (h : 3 ^ (j + 1) ∣ 4 ^ d - 1) : 3 ^ j ∣ d := by
  -- Lifting the exponent: the 3-count of 4^d − 1^d is the 3-count of 4 − 1 plus that of d.
  have hm := Nat.multiplicity_pow_sub_pow (p := 3) ⟨1, rfl⟩ (by norm_num : 1 < 4)
    (by norm_num : 3 ∣ 4 - 1) (by norm_num : ¬ 3 ∣ 4) hd
  rw [one_pow, show (4 - 1 : Nat) = 3 from rfl, Nat.Prime.multiplicity_self] at hm
  -- 4^d − 1 is positive, so its 3-count is finite and at least j + 1.
  have hpos : 0 < 4 ^ d - 1 := by
    have : 4 ≤ 4 ^ d := Nat.le_self_pow hd 4
    omega
  have hfin : FiniteMultiplicity 3 (4 ^ d - 1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by norm_num, hpos⟩
  have hle := hfin.le_multiplicity_of_pow_dvd h
  -- So d has at least j factors 3.
  exact pow_dvd_of_le_multiplicity (by omega)

/-- The claim `ladder_remainders`. Two rungs `a < b` below `3^j` with the same remainder would
give `3^(j+1)` dividing `(4^(b−a) − 1) · (3 · rung + 1)`; the second factor has no 3 in it, so
`3^j` divides `b − a` (`three_pow_dvd_of_four_pow`), which is too small. So the first `3^j` rungs
have different remainders, and since there are exactly `3^j` remainders, each one is taken. -/
theorem ladder_remainders_holds : ladder_remainders := by
  intro j u r hr
  -- Different rungs below 3^j have different remainders.
  have inj : ∀ a b : Nat, a < 3 ^ j → b < 3 ^ j →
      (fun x : Nat => 4 * x + 1)^[a] u % 3 ^ j = (fun x : Nat => 4 * x + 1)^[b] u % 3 ^ j →
      a = b := by
    intro a b ha hb h
    wlog hab : a ≤ b generalizing a b
    · exact (this b a hb ha h.symm (by omega)).symm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rcases Nat.eq_zero_or_pos d with hd | hd
    · omega
    exfalso
    have hrel : 3 * (fun x : Nat => 4 * x + 1)^[a + d] u + 1 =
        4 ^ d * (3 * (fun x : Nat => 4 * x + 1)^[a] u + 1) := by
      rw [ladder_closed, ladder_closed, pow_add]
      ring
    generalize (fun x : Nat => 4 * x + 1)^[a] u = ra at h hrel
    generalize (fun x : Nat => 4 * x + 1)^[a + d] u = rb at h hrel
    -- The later rung is at least the earlier one.
    have hge : 3 * ra + 1 ≤ 3 * rb + 1 := by
      rw [hrel]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have hab' : ra ≤ rb := by omega
    -- 3^j divides their difference, so 3^(j+1) divides three times it.
    have hdiff : 3 ^ j ∣ rb - ra := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    have h3 : 3 ^ (j + 1) ∣ 3 * (rb - ra) := by
      rw [pow_succ, mul_comm (3 ^ j) 3]
      exact Nat.mul_dvd_mul_left 3 hdiff
    -- Three times the difference is (4^d − 1)(3 · earlier rung + 1).
    have hprod : (4 ^ d - 1) * (3 * ra + 1) = 3 * (rb - ra) := by
      rw [Nat.sub_mul, one_mul, ← hrel]
      omega
    rw [← hprod] at h3
    -- 3 · rung + 1 has no factor 3, so 3^(j+1) divides 4^d − 1.
    have hcop : Nat.Coprime (3 ^ (j + 1)) (3 * ra + 1) :=
      Nat.Coprime.pow_left (j + 1) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))
    have h4 : 3 ^ (j + 1) ∣ 4 ^ d - 1 := hcop.dvd_of_dvd_mul_right h3
    -- Then 3^j divides d, but 0 < d < 3^j.
    have := Nat.le_of_dvd hd (three_pow_dvd_of_four_pow j d (by omega) h4)
    omega
  -- The map from the first 3^j rungs to the 3^j remainders is one-to-one, so it is onto.
  let g : Fin (3 ^ j) → Fin (3 ^ j) := fun i =>
    ⟨(fun x : Nat => 4 * x + 1)^[i.1] u % 3 ^ j, Nat.mod_lt _ (by positivity)⟩
  have hg : Function.Injective g := fun a b hab =>
    Fin.ext (inj a.1 b.1 a.2 b.2 (congrArg Fin.val hab))
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hg) ⟨r, hr⟩
  have hi' : (fun x : Nat => 4 * x + 1)^[i.1] u % 3 ^ j = r := congrArg Fin.val hi
  exact ⟨i.1, ⟨i.2, hi'⟩, fun k hk => inj k i.1 hk.1 i.2 (hk.2.trans hi'.symm)⟩

end RNS.CollatzLaws

#print axioms RNS.CollatzLaws.same_quotient_step
#print axioms RNS.CollatzLaws.pioneer_peaks_holds
#print axioms RNS.CollatzLaws.three_pow_period_holds
#print axioms RNS.CollatzLaws.run_periodic_step
#print axioms RNS.CollatzLaws.ternary_zeros_two_pow_holds
#print axioms RNS.CollatzLaws.ladder_remainders_holds
