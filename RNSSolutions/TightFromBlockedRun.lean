/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.TightFromBlockedRun.Conclusions
import Mathlib.Tactic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.Interval

/-!
# Proofs for TightFromBlockedRun

* `near_of_small`: a signed distance of at most one part is near.
* Dirichlet: the remainders of `j * k` for `j = 0, …, n - 1`, sorted into `n`
  equal boxes of the lap, together with the end of the lap put in the last box:
  two share a box, and their difference is a consecutive speed at most one part
  from the start.
* One-step replacement: write the old runner's position as a whole number of
  laps `a` plus a signed remainder `e`. If `a` shares a prime wheel with `r`,
  the runner `r / p` is near. Otherwise the inverse of `a` for `r` gives a speed
  `b` in the right range, and `b * k` is a whole number of laps plus
  `(M ± b * e) / r`, which the range bounds keep within one part.
* Tightness: check the two conditions from the blocked run.
-/

namespace RNS.TightFromBlockedRun

open RNS.LonelyRunner

/-- **Routine.** Being near depends only on the remainder. -/
theorem near_congr (n M : ℕ) (y y' : ℤ) (h : y % (M : ℤ) = y' % (M : ℤ)) :
    near n M y ↔ near n M y' := by
  unfold near
  rw [h]

/-- **Routine.** A position whose n-fold multiple lies between −M and M is near the start. -/
theorem near_of_small (n M : ℕ) (z : ℤ) (hn : 2 ≤ n) (hM : 0 < M)
    (h1 : (n : ℤ) * z ≤ M) (h2 : -(M : ℤ) ≤ (n : ℤ) * z) : near n M z := by
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  unfold near
  -- Two cases on the sign of z.
  rcases le_or_gt 0 z with hz | hz
  -- z ≥ 0: z is its own remainder.
  · left
    have hzM : z < M := by nlinarith
    rw [Int.emod_eq_of_lt hz hzM]
    exact h1
  -- z < 0: the remainder is z + M.
  · right
    have hzM : -(M : ℤ) < z := by nlinarith
    have hmod : z % (M : ℤ) = z + M := by
      rw [← Int.add_mul_emod_self_left z M 1, mul_one]
      exact Int.emod_eq_of_lt (by linarith) (by linarith)
    rw [hmod]
    linarith

/-- The claim `consecutive_covered` (Dirichlet's box argument). -/
theorem consecutive_covered_holds : consecutive_covered := by
  -- Take the time k/M.
  intro n hn M hM k
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  -- x(j) is the position of the speed-j runner, as a remainder in 0 … M − 1.
  set x : ℕ → ℤ := fun j => ((j : ℤ) * k) % (M : ℤ) with hx
  have hx0 : ∀ j, 0 ≤ x j := fun j => Int.emod_nonneg _ (ne_of_gt hM')
  have hx1 : ∀ j, x j < M := fun j => Int.emod_lt_of_pos _ hM'
  -- Put each of the n + 1 runners 0 … n into one of n boxes: box ⌊n x(j) / M⌋, and the last runner
  -- into the top box.
  set f : ℕ → ℤ := fun j => if j < n then ((n : ℤ) * x j) / (M : ℤ) else (n : ℤ) - 1 with hf
  have hmaps : Set.MapsTo f (Finset.range (n + 1) : Set ℕ) (Finset.Ico (0 : ℤ) n : Set ℤ) := by
    intro j _
    rw [Finset.mem_coe, Finset.mem_Ico]
    by_cases hj : j < n
    · simp only [hf, hj, ↓reduceIte]
      refine ⟨Int.ediv_nonneg (by nlinarith [hx0 j]) hM'.le, ?_⟩
      apply Int.ediv_lt_of_lt_mul hM'
      nlinarith [hx1 j]
    · simp only [hf, hj, ↓reduceIte]
      constructor <;> linarith
  -- n + 1 runners, n boxes,
  have hcard : (Finset.Ico (0 : ℤ) n).card < (Finset.range (n + 1)).card := by
    rw [Int.card_Ico, Finset.card_range]
    simp
  -- so two share a box.
  obtain ⟨i, hi, j, hj, hij, hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi hj
  -- the box bounds
  have box : ∀ l, l < n → (f l) * M ≤ (n : ℤ) * x l ∧ (n : ℤ) * x l < (f l + 1) * M := by
    intro l hl
    simp only [hf, hl, ↓reduceIte]
    exact ⟨Int.ediv_mul_le _ (ne_of_gt hM'), Int.lt_ediv_add_one_mul_self _ hM'⟩
  -- two points in one box give a consecutive speed near the start
  -- (If two runners a < b share a box, then b − a is a consecutive speed near the start.)
  have key : ∀ a b : ℕ, a < b → b ≤ n → f a = f b →
      ∃ v ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1), near n M (v * k) := by
    intro a b hab hb hfab
    -- Two cases: b is a real runner, or the extra one.
    by_cases hbn : b < n
    -- b < n: the positions of a and b are within one box width,
    · obtain ⟨ha1, ha2⟩ := box a (by omega)
      obtain ⟨hb1, hb2⟩ := box b hbn
      rw [hfab] at ha1 ha2
      refine ⟨(b : ℤ) - a, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        constructor
        · have : (a : ℤ) < b := by exact_mod_cast hab
          linarith
        · have : (b : ℤ) < n := by exact_mod_cast hbn
          linarith
      -- and (b − a) k has the same remainder as x(b) − x(a), which is small.
      · have hcong : (((b : ℤ) - a) * k) % (M : ℤ) = (x b - x a) % (M : ℤ) := by
          rw [sub_mul, Int.sub_emod]
        rw [near_congr n M _ _ hcong]
        have e1 : (f b + 1) * (M : ℤ) = f b * M + M := by ring
        rw [e1] at ha2 hb2
        apply near_of_small n M _ hn hM
        · linarith
        · linarith
    -- b = n: then a shares the top box,
    · have hbn' : b = n := by omega
      have hfb : f b = (n : ℤ) - 1 := by simp [hf, hbn']
      -- a is not 0 (runner 0 is in box 0, not the top),
      have ha0 : a ≠ 0 := by
        rintro rfl
        have h0 : f 0 = 0 := by simp [hf, hx, show 0 < n by omega]
        rw [h0, hfb] at hfab
        linarith
      obtain ⟨ha1, _⟩ := box a (by omega)
      rw [hfab, hfb] at ha1
      -- and a itself is within one n-th of a full lap.
      refine ⟨(a : ℤ), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        constructor
        · have : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
          exact_mod_cast this
        · have : (a : ℤ) < n := by exact_mod_cast (show a < n by omega)
          linarith
      · unfold near
        right
        simp only [hx] at ha1
        linarith
  -- Apply this to the two runners in one box, in order.
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h (by omega) hfij
  · exact key j i h (by omega) hfij.symm

/-- The claim `blocked_run_short`. -/
theorem blocked_run_short_holds : blocked_run_short := by
  intro r lo hi hr hrun
  -- Suppose the run has at least r members.
  by_contra hlong
  have hlong' := not_le.mp hlong
  have hr' : (0 : ℤ) < r := by omega
  -- Then it contains b, the number in it leaving remainder 1 on division by r,
  set b : ℤ := lo + (1 - lo) % r with hb
  have h0 : 0 ≤ (1 - lo) % r := Int.emod_nonneg _ (ne_of_gt hr')
  have h1 : (1 - lo) % r < r := Int.emod_lt_of_pos _ hr'
  apply hrun b (by linarith) (by linarith)
  -- which shares no factor with r. Contradiction.
  rw [← Int.isCoprime_iff_gcd_eq_one]
  have hdecomp := Int.emod_add_ediv_mul (1 - lo) r
  refine ⟨(1 - lo) / r, 1, ?_⟩
  rw [hb]
  linarith

/-- **Step.** The case e < 0 of `one_step_replacement`: the unchanged speed b with a × b
leaving remainder 1 on division by r is near the start. -/
private theorem near_of_neg_remainder {n M : ℕ} {Y : Finset ℤ} {r m k a e u v : ℤ} (hn : 2 ≤ n)
    (hM : 0 < M) (hr0 : (0 : ℤ) < r) (hrn' : (0 : ℤ) ≤ (n : ℤ) - r) (hm : 2 ≤ m)
    (hq : ∀ q : ℤ, IsCoprime q r → ∃ b ∈ Y, m * (n - r) ≤ b ∧ b ≤ n + r ∧ r ∣ b - q)
    (hy : r * k = a * M + e) (he1 : (n : ℤ) * e ≤ M) (he2 : -(M : ℤ) ≤ (n : ℤ) * e)
    (huv : u * a + v * r = 1)
    (hbig : (M : ℤ) < (n : ℤ) * (m * e) ∨ (n : ℤ) * (m * e) < -(M : ℤ))
    (hneg : e < 0) : ∃ x ∈ Y, near n M (x * k) := by
  have hmne : (n : ℤ) * (m * e) < -(M : ℤ) := by
    have hme : m * e < 0 := mul_neg_of_pos_of_neg (by omega) hneg
    have hnme : (n : ℤ) * (m * e) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hme.le
    rcases hbig with h | h
    · exfalso; linarith
    · exact h
  obtain ⟨b, hbmem, hb2, hb1, c, hc⟩ := hq u ⟨a, v, by linarith⟩
  have hab : a * b = 1 + r * (a * c - v) := by linear_combination a * hc + huv
  have hb0 : 0 ≤ b := by nlinarith
  refine ⟨b, hbmem, ?_⟩
  -- (b times r k = b (aM + e).)
  have hthis : r * (b * k) = b * (a * M + e) := by rw [← hy]; ring
  -- So r divides M + b e,
  obtain ⟨z, hz⟩ : r ∣ (M : ℤ) + b * e :=
    ⟨b * k - (a * c - v) * M, by linear_combination -hthis - (M : ℤ) * hab⟩
  -- and b k is z plus a whole number of laps.
  have hbk : b * k = z + M * (a * c - v) := by
    apply mul_left_cancel₀ (ne_of_gt hr0)
    linear_combination hthis + (M : ℤ) * hab + hz
  have hcong : (b * k) % (M : ℤ) = z % (M : ℤ) := by
    rw [hbk]; exact Int.add_mul_emod_self_left _ _ _
  rw [near_congr n M _ _ hcong]
  have hrz' : r * ((n : ℤ) * z) = (n : ℤ) * M + (n : ℤ) * b * e := by
    rw [show r * ((n : ℤ) * z) = (n : ℤ) * (r * z) by ring, ← hz]; ring
  -- The bounds on b (from the hypothesis) and on e give −M ≤ n z ≤ M.
  have h1 : b * ((n : ℤ) * e) ≤ (m * ((n : ℤ) - r)) * ((n : ℤ) * e) :=
    mul_le_mul_of_nonpos_right hb2 (by nlinarith)
  have h2 : ((n : ℤ) - r) * ((n : ℤ) * (m * e)) ≤ ((n : ℤ) - r) * (-(M : ℤ)) :=
    mul_le_mul_of_nonneg_left hmne.le hrn'
  have h3 : b * (-((n : ℤ) * e)) ≤ ((n : ℤ) + r) * M :=
    mul_le_mul hb1 (by linarith) (by nlinarith) (by linarith)
  apply near_of_small n M _ hn hM
  · apply le_of_mul_le_mul_left _ hr0
    linarith
  · apply le_of_mul_le_mul_left _ hr0
    linarith

/-- **Routine.** A point and its mirror image are equally near the start. -/
private theorem near_of_near_neg {n M : ℕ} {y : ℤ} (hM : 0 < M) (h : near n M (-y)) :
    near n M y := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h0 := Int.emod_nonneg y hM'.ne'
  have h1 := Int.emod_lt_of_pos y hM'
  unfold near at h ⊢
  by_cases hy : y % (M : ℤ) = 0
  -- At the start itself there is nothing to do.
  · left
    rw [hy, mul_zero]
    exact hM'.le
  -- Otherwise the mirror image has remainder M − (remainder of y).
  · have hy0 : 0 < y % (M : ℤ) := lt_of_le_of_ne h0 (Ne.symm hy)
    have hneg : (-y) % (M : ℤ) = M - y % (M : ℤ) := by
      have hd := Int.emod_add_ediv_mul y M
      rw [show -y = (M - y % (M : ℤ)) + M * (-(y / (M : ℤ)) - 1) by linear_combination hd,
        Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by linarith) (by linarith)
    rw [hneg, sub_sub_cancel] at h
    exact h.symm

/-- **Step.** The case e > 0 of `one_step_replacement`: the mirror image of the case e < 0 (run the
clock backwards). -/
private theorem near_of_pos_remainder {n M : ℕ} {Y : Finset ℤ} {r m k a e u v : ℤ} (hn : 2 ≤ n)
    (hM : 0 < M) (hr0 : (0 : ℤ) < r) (hrn' : (0 : ℤ) ≤ (n : ℤ) - r) (hm : 2 ≤ m)
    (hq : ∀ q : ℤ, IsCoprime q r → ∃ b ∈ Y, m * (n - r) ≤ b ∧ b ≤ n + r ∧ r ∣ b - q)
    (hy : r * k = a * M + e) (he1 : (n : ℤ) * e ≤ M) (he2 : -(M : ℤ) ≤ (n : ℤ) * e)
    (huv : u * a + v * r = 1)
    (hbig : (M : ℤ) < (n : ℤ) * (m * e) ∨ (n : ℤ) * (m * e) < -(M : ℤ))
    (hpos : 0 < e) : ∃ x ∈ Y, near n M (x * k) := by
  have hbig' : (M : ℤ) < (n : ℤ) * (m * -e) ∨ (n : ℤ) * (m * -e) < -(M : ℤ) := by
    rw [mul_neg, mul_neg]
    rcases hbig with h | h
    · right
      linarith
    · left
      linarith
  obtain ⟨x, hx, h⟩ := near_of_neg_remainder (k := -k) (a := -a) (e := -e) (u := -u) (v := v)
    hn hM hr0 hrn' hm hq (by linear_combination -hy) (by rw [mul_neg]; linarith)
    (by rw [mul_neg]; linarith) (by linear_combination huv) hbig' (by linarith)
  rw [mul_neg] at h
  exact ⟨x, hx, near_of_near_neg hM h⟩

/-- The claim `one_step_replacement`. Roadmap: if some speed other than r is near, done; if m × r is
near, done. Otherwise write r × k = aM + e with e small; m × e is not small. If a prime p of r
divides a, the speed r / p is near. If a is coprime to r, an unchanged speed b with a × b ≡ ±1
(mod r) is near. -/
theorem one_step_replacement_holds : one_step_replacement := by
  -- Take the time k/M.
  intro n X r m hn hr1 hrn hm hX hpr hq M hM k
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hr0 : (0 : ℤ) < r := by omega
  -- Some speed x of the old set is near.
  obtain ⟨x, hx, hnear⟩ := hX M hM k
  -- If it is not r, it is still in the new set.
  by_cases hxr : x = r
  swap
  · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxr, hx⟩), hnear⟩
  rw [hxr] at hnear
  -- If m × r is near, done.
  by_cases hmr : near n M (m * r * k)
  · exact ⟨m * r, Finset.mem_insert_self _ _, hmr⟩
  -- the old runner: a whole number of laps plus a signed remainder
  obtain ⟨a, e, hy, he1, he2⟩ : ∃ a e : ℤ, r * k = a * M + e ∧ (n : ℤ) * e ≤ M ∧
      -(M : ℤ) ≤ (n : ℤ) * e := by
    have hd := Int.emod_add_ediv_mul (r * k) M
    have hρ0 : 0 ≤ (r * k) % (M : ℤ) := Int.emod_nonneg _ (ne_of_gt hM')
    have hρ1 : (r * k) % (M : ℤ) < M := Int.emod_lt_of_pos _ hM'
    rcases hnear with h | h
    · exact ⟨(r * k) / M, (r * k) % M, by linarith, h, by nlinarith⟩
    · refine ⟨(r * k) / M + 1, (r * k) % M - M, ?_, by nlinarith, by nlinarith⟩
      linarith [show ((r * k) / (M : ℤ) + 1) * M = (r * k) / M * M + M by ring]
  -- the sped-up runner is not near, so m * e is more than one part
  have hbig : (M : ℤ) < (n : ℤ) * (m * e) ∨ (n : ℤ) * (m * e) < -(M : ℤ) := by
    by_contra hsmall
    rw [not_or, not_lt, not_lt] at hsmall
    apply hmr
    have hcong : (m * r * k) % (M : ℤ) = (m * e) % (M : ℤ) := by
      rw [show m * r * k = m * e + M * (m * a) by rw [mul_assoc, hy]; ring]
      exact Int.add_mul_emod_self_left _ _ _
    rw [near_congr n M _ _ hcong]
    exact near_of_small n M _ hn hM hsmall.1 hsmall.2
  by_cases hg : Int.gcd a r = 1
  swap
  · -- a prime wheel of r divides a: the runner r / p is near
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have hpd' : (p : ℤ) ∣ (Int.gcd a r : ℤ) := Int.natCast_dvd_natCast.mpr hpd
    have hpa : (p : ℤ) ∣ a := dvd_trans hpd' (Int.gcd_dvd_left a r)
    have hpr' : (p : ℤ) ∣ r := dvd_trans hpd' (Int.gcd_dvd_right a r)
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    obtain ⟨w, hw⟩ := hpr'
    obtain ⟨a', ha'⟩ := hpa
    have hwmem := hpr p hp ⟨w, hw⟩
    have hrw : r / (p : ℤ) = w := by rw [hw]; exact Int.mul_ediv_cancel_left w (by omega)
    rw [hrw] at hwmem
    refine ⟨w, hwmem, ?_⟩
    set e' : ℤ := w * k - a' * M with he'
    have hee : e = (p : ℤ) * e' := by
      rw [he']
      have : (p : ℤ) * (w * k) = (p : ℤ) * a' * M + e := by rw [← mul_assoc, ← hw, ← ha']; exact hy
      linear_combination -this
    have hcong : (w * k) % (M : ℤ) = e' % (M : ℤ) := by
      rw [show w * k = e' + M * a' by rw [he']; ring]
      exact Int.add_mul_emod_self_left _ _ _
    rw [near_congr n M _ _ hcong]
    have hz : (n : ℤ) * e = (p : ℤ) * ((n : ℤ) * e') := by rw [hee]; ring
    rcases le_or_gt 0 ((n : ℤ) * e') with hpos | hneg
    · apply near_of_small n M _ hn hM
      · nlinarith
      · linarith
    · apply near_of_small n M _ hn hM
      · linarith
      · nlinarith
  · -- a shares no factor with r: use the inverse of a for r
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
    have hrn' : (0 : ℤ) ≤ (n : ℤ) - r := by linarith
    rcases lt_trichotomy e 0 with hneg | hzero | hpos
    · -- e < 0: the speed b with a * b leaving remainder 1
      exact near_of_neg_remainder hn hM hr0 hrn' hm hq hy he1 he2 huv hbig hneg
    · -- e = 0 would make m × e small. Contradiction.
      exfalso
      rw [hzero, mul_zero, mul_zero] at hbig
      rcases hbig with h | h <;> linarith
    · -- e > 0: the speed b with a * b leaving remainder -1
      exact near_of_pos_remainder hn hM hr0 hrn' hm hq hy he1 he2 huv hbig hpos

/-! ## Several sped-up runners

Runners are sped
up one at a time in increasing order (`stage_value`); each step is `one_step_replacement`. -/

/-- **Routine.** A larger set of speeds is never strictly lonely if a smaller one is. -/
theorem never_strictly_lonely_mono (n : ℕ) {X Y : Finset ℤ} (h : X ⊆ Y)
    (hX : never_strictly_lonely n X) : never_strictly_lonely n Y := by
  intro M hM k
  obtain ⟨v, hv, hnear⟩ := hX M hM k
  exact ⟨v, h hv, hnear⟩

/-- The claim `accelerated_large`, from `blocked_run_short`. -/
theorem accelerated_large_step (hshort : blocked_run_short) : accelerated_large := by
  intro n r m hr1 hrn hm hrun
  -- The run from n − r to m(n − r) − 1 has fewer than r members.
  have h := hshort r _ _ hr1 hrun
  have h1 : (n : ℤ) - r ≤ (m - 1) * ((n : ℤ) - r) :=
    le_mul_of_one_le_left (by linarith) (by linarith)
  constructor <;> linarith

/-- The claim `accelerated_large`, proved outright. -/
theorem accelerated_large_holds : accelerated_large :=
  accelerated_large_step blocked_run_short_holds

/-- The claim `accelerated_even`. -/
theorem accelerated_even_holds : accelerated_even := by
  intro n r m hr1 hrn hm hrun
  -- Suppose r is odd.
  by_contra hodd
  -- Let s = n − r.
  set s : ℤ := (n : ℤ) - r with hs
  have hs1 : 1 ≤ s := by omega
  -- Some power of 2 is at least s.
  have hex : ∃ k : ℕ, s ≤ 2 ^ k := by
    refine ⟨s.toNat, ?_⟩
    have h : s.toNat ≤ 2 ^ s.toNat := Nat.lt_two_pow_self.le
    have h2 : ((s.toNat : ℕ) : ℤ) ≤ ((2 ^ s.toNat : ℕ) : ℤ) := by exact_mod_cast h
    have hc : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
    push_cast at h2
    linarith
  classical
  -- Take the smallest such power, 2^k.
  obtain ⟨k, hk, hmin⟩ : ∃ k : ℕ, s ≤ 2 ^ k ∧ ∀ j : ℕ, j < k → ¬ s ≤ 2 ^ j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j h => Nat.find_min hex h⟩
  -- It is below 2s,
  have hk2 : (2 : ℤ) ^ k ≤ 2 * s - 1 := by
    cases k with
    | zero =>
      rw [pow_zero] at hk ⊢
      omega
    | succ k' =>
      have h := not_le.mp (hmin k' (Nat.lt_succ_self k'))
      rw [pow_succ]
      linarith
  -- so it lies in the blocked run from s to m s − 1.
  have hrange : 2 * s - 1 ≤ m * s - 1 := by nlinarith
  -- But a power of 2 shares no factor with an odd r. Contradiction.
  apply hrun (2 ^ k) hk (by linarith)
  rw [← Int.isCoprime_iff_gcd_eq_one]
  apply IsCoprime.pow_right
  have h2 : r % 2 = 1 := by omega
  refine ⟨1, -(r / 2), ?_⟩
  omega

/-- The speed of runner `j` once the runners up to `t` have been sped up. -/
def stage_value (mult : ℤ → ℤ) (t : ℕ) (j : ℤ) : ℤ := if j ≤ (t : ℤ) then mult j * j else j

/-- **Routine.** Going from stage `t` to stage `t + 1` changes no speed but runner `t + 1`'s. -/
private theorem stage_value_of_ne {mult : ℤ → ℤ} {t : ℕ} {r j : ℤ} (hr : r = (t : ℤ) + 1)
    (hj : j ≠ r) : stage_value mult (t + 1) j = stage_value mult t j := by
  unfold stage_value
  push_cast
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- **Routine.** Runner `t + 1` still has its own speed at stage `t`. -/
private theorem stage_value_before {mult : ℤ → ℤ} {t : ℕ} {r : ℤ} (hr : r = (t : ℤ) + 1) :
    stage_value mult t r = r := by
  unfold stage_value
  exact if_neg (by omega)

/-- **Routine.** Runner `t + 1` is sped up at stage `t + 1`. -/
private theorem stage_value_after {mult : ℤ → ℤ} {t : ℕ} {r : ℤ} (hr : r = (t : ℤ) + 1) :
    stage_value mult (t + 1) r = mult r * r := by
  unfold stage_value
  exact if_pos (by push_cast; omega)

/-- **Routine.** Dividing a speed by one of its prime wheels leaves a speed at most half as big. -/
private theorem div_prime_speed {r : ℤ} {p : ℕ} (hr1 : 1 ≤ r) (hp : p.Prime) (hpr : (p : ℤ) ∣ r) :
    1 ≤ r / p ∧ 2 * (r / p) ≤ r := by
  obtain ⟨w, hw⟩ := hpr
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hrw : r / (p : ℤ) = w := by
    rw [hw]
    exact Int.mul_ediv_cancel_left w (by omega)
  rw [hrw]
  have hw1 : 1 ≤ w := by
    by_contra h
    have h' := not_le.mp h
    nlinarith
  exact ⟨hw1, by nlinarith⟩

/-- **Step.** Every remainder `q` sharing no factor with `r` is the remainder of a speed `b` past the
blocked run of `r`, at most `n - 1`, different from `r` and sharing no factor with it. -/
private theorem coprime_speed {n r m q : ℤ} (hr2 : 2 ≤ r)
    (hrun : blocked_run r (n - r) (m * (n - r) - 1)) (hq : IsCoprime q r) :
    ∃ b : ℤ, m * (n - r) ≤ b ∧ b ≤ n - 1 ∧ b ≠ r ∧ r ∣ b - q ∧ IsCoprime b r := by
  have hr0 : (0 : ℤ) < r := by omega
  -- Move q into n − r … n − 1 by adding a multiple of r.
  have h0 : 0 ≤ (q - (n - r)) % r := Int.emod_nonneg _ hr0.ne'
  have h1 : (q - (n - r)) % r < r := Int.emod_lt_of_pos _ hr0
  have hdecomp := Int.emod_add_ediv_mul (q - (n - r)) r
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (n - r) + (q - (n - r)) % r := ⟨_, rfl⟩
  have hbq : b = q + r * (-((q - (n - r)) / r)) := by rw [hb]; linarith
  -- That speed b still shares no factor with r,
  have hcop : IsCoprime b r := by
    obtain ⟨s, t, hst⟩ := hq
    refine ⟨s, t + s * ((q - (n - r)) / r), ?_⟩
    rw [hbq]
    linear_combination hst
  refine ⟨b, ?_, by linarith, ?_, ⟨-((q - (n - r)) / r), by rw [hbq]; ring⟩, hcop⟩
  -- so it is outside the blocked run,
  · by_contra hlt
    have hlt' := not_le.mp hlt
    exact hrun b (by linarith) (by linarith) (Int.isCoprime_iff_gcd_eq_one.mp hcop.symm)
  -- and it is not r itself (r is at least 2, so not coprime to itself).
  · intro h
    rw [h] at hcop
    rcases Int.isUnit_iff.mp (isCoprime_self.mp hcop) with h2 | h2 <;> omega

/-- **Step.** Speeding the runners up one at a time: at every stage `t` (the runners up to `t`
sped up), the speeds are never strictly lonely. Stage 0 is the consecutive speeds; each later
stage is one `one_step_replacement`, whose two conditions hold because a sped-up runner is above
half the field and even (`accelerated_large`, `accelerated_even`). -/
private theorem stages_never_strictly_lonely (n : ℕ) (mult : ℤ → ℤ) (hn : 2 ≤ n)
    (hrun : ∀ r, 1 ≤ r → r ≤ (n : ℤ) - 1 → 2 ≤ mult r →
      blocked_run r ((n : ℤ) - r) (mult r * ((n : ℤ) - r) - 1))
    (hcases : ∀ j, mult j = 1 ∨ 2 ≤ mult j)
    (hlarge : ∀ r, 1 ≤ r → r ≤ (n : ℤ) - 1 → 2 ≤ mult r →
      (n : ℤ) + 1 ≤ 2 * r ∧ mult r * ((n : ℤ) - r) ≤ (n : ℤ) - 1)
    (heven : ∀ r, 1 ≤ r → r ≤ (n : ℤ) - 1 → 2 ≤ mult r → 2 ∣ r) :
    ∀ t : ℕ, t ≤ n - 1 →
      never_strictly_lonely n ((Finset.Icc (1 : ℤ) ((n : ℤ) - 1)).image (stage_value mult t)) := by
  intro t
  induction t with
  -- Stage 0 is the consecutive speeds.
  | zero =>
    intro _
    apply never_strictly_lonely_mono n _ (consecutive_covered_holds n hn)
    intro j hj
    refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
    have := (Finset.mem_Icc.mp hj).1
    unfold stage_value
    split_ifs with h
    · push_cast at h; omega
    · rfl
  -- From stage t to stage t + 1: runner r = t + 1 is considered.
  | succ t ih =>
    intro ht
    have ih' := ih (by omega)
    obtain ⟨r, hr⟩ : ∃ r : ℤ, r = (t : ℤ) + 1 := ⟨_, rfl⟩
    have hr1 : 1 ≤ r := by omega
    have hrn : r ≤ (n : ℤ) - 1 := by omega
    have hrI : r ∈ Finset.Icc (1 : ℤ) ((n : ℤ) - 1) := Finset.mem_Icc.mpr ⟨hr1, hrn⟩
    -- Every other runner keeps its stage-t speed; runner r had speed r and now has mult(r) × r.
    have hgj : ∀ j, j ≠ r → stage_value mult (t + 1) j = stage_value mult t j :=
      fun j hj => stage_value_of_ne hr hj
    have hgr : stage_value mult t r = r := stage_value_before hr
    have hgr' : stage_value mult (t + 1) r = mult r * r := stage_value_after hr
    rcases hcases r with h1 | h2
    · -- runner r is not sped up: nothing changes
      apply never_strictly_lonely_mono n _ ih'
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
      by_cases hjr : j = r
      · rw [hjr, hgr, hgr', h1, one_mul]
      · exact hgj j hjr
    · -- runner r is sped up: one replacement
      have hstep := one_step_replacement_holds n
        ((Finset.Icc (1 : ℤ) ((n : ℤ) - 1)).image (stage_value mult t)) r (mult r) hn hr1
        (by linarith) h2 ih' ?c1 ?c2
      · apply never_strictly_lonely_mono n _ hstep
        intro y hy
        rcases Finset.mem_insert.mp hy with h | h
        · rw [h]
          exact Finset.mem_image.mpr ⟨r, hrI, hgr'⟩
        · obtain ⟨hyr, hyX⟩ := Finset.mem_erase.mp h
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hyX
          have hjr : j ≠ r := by
            rintro rfl
            exact hyr hgr
          exact Finset.mem_image.mpr ⟨j, hj, hgj j hjr⟩
      · -- the runner r / p is an unchanged speed
        intro p hp hpr
        obtain ⟨hw1, hw2⟩ := div_prime_speed hr1 hp hpr
        obtain ⟨w, hw⟩ : ∃ w : ℤ, w = r / (p : ℤ) := ⟨_, rfl⟩
        rw [← hw] at hw1 hw2 ⊢
        have hwm : mult w = 1 := by
          rcases hcases w with h | h
          · exact h
          · exfalso
            have := (hlarge w hw1 (by linarith) h).1
            linarith
        apply Finset.mem_insert_of_mem
        refine Finset.mem_erase.mpr ⟨by linarith, Finset.mem_image.mpr
          ⟨w, Finset.mem_Icc.mpr ⟨hw1, by linarith⟩, ?_⟩⟩
        unfold stage_value
        split_ifs
        · rw [hwm, one_mul]
        · rfl
      · -- each coprime remainder has an unchanged speed from n - r to n - 1
        intro q hq
        obtain ⟨r2, hr2⟩ := heven r hr1 hrn h2
        obtain ⟨b, hbbig, hbn, hbr, hbq, hcop⟩ :=
          coprime_speed (by omega) (hrun r hr1 hrn h2) hq
        -- The run starts at n − r, which is at least 1, so b is at least 1,
        have hb1 : 1 ≤ b := by
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ mult r - 2 by linarith)
            (show (0 : ℤ) ≤ (n : ℤ) - r - 1 by linarith)]
        -- and not sped up at stage t (two even speeds are not coprime).
        have hgb : stage_value mult t b = b := by
          unfold stage_value
          split_ifs with hbt
          · rcases hcases b with hmb | hmb
            · rw [hmb, one_mul]
            · exfalso
              obtain ⟨b2, hb2⟩ := heven b hb1 hbn hmb
              obtain ⟨s, t', hst⟩ := hcop
              have h2one : (2 : ℤ) ∣ 1 := by
                rw [← hst, hb2, hr2]
                exact ⟨s * b2 + t' * r2, by ring⟩
              omega
          · rfl
        refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbr, Finset.mem_image.mpr
          ⟨b, Finset.mem_Icc.mpr ⟨hb1, hbn⟩, hgb⟩⟩), hbbig, by linarith, hbq⟩

/-- The claim `several_acceleration_tight`, from `FieldSizeTimes`. Roadmap: every sped-up speed is
above n and even (from `accelerated_large` and `accelerated_even`); the new speeds are all
different, so there are n − 1 of them; at time 1/n none is a multiple of n, so the set is
lonely; and speeding the runners up one at a time (`stage_value`), each step a
`one_step_replacement`, shows it is never strictly lonely. -/
theorem several_acceleration_tight_step (hF : RNS.FieldSizeTimes.field_size_far_iff) :
    several_acceleration_tight := by
  intro n mult hn hmult hrun
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hlarge : ∀ r, 1 ≤ r → r ≤ (n : ℤ) - 1 → 2 ≤ mult r →
      (n : ℤ) + 1 ≤ 2 * r ∧ mult r * ((n : ℤ) - r) ≤ (n : ℤ) - 1 :=
    fun r h1 h2 hm => accelerated_large_holds n r (mult r) h1 (by linarith) hm (hrun r h1 h2 hm)
  have heven : ∀ r, 1 ≤ r → r ≤ (n : ℤ) - 1 → 2 ≤ mult r → 2 ∣ r :=
    fun r h1 h2 hm => accelerated_even_holds n r (mult r) h1 h2 hm (hrun r h1 h2 hm)
  -- Each multiplier is 1 or at least 2.
  have hcases : ∀ j, mult j = 1 ∨ 2 ≤ mult j := fun j => by have := hmult j; omega
  -- what a sped-up speed looks like
  have hbig : ∀ j, 1 ≤ j → j ≤ (n : ℤ) - 1 → 2 ≤ mult j →
      (n : ℤ) + 1 ≤ mult j * j ∧ 0 < mult j * ((n : ℤ) - j) ∧
        mult j * ((n : ℤ) - j) ≤ (n : ℤ) - 1 := by
    intro j h1 h2 hm
    obtain ⟨_, hl2⟩ := hlarge j h1 h2 hm
    have h2n : 2 * (n : ℤ) ≤ mult j * n :=
      mul_le_mul_of_nonneg_right hm (by linarith)
    refine ⟨by linarith, mul_pos (by omega) (by omega), hl2⟩
  -- the number of distinct speeds
  -- The new speeds are all different:
  have hinj : Set.InjOn (fun j => mult j * j) (Finset.Icc (1 : ℤ) ((n : ℤ) - 1) : Set ℤ) := by
    intro a ha b hb hab
    rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
    simp only at hab
    -- compare two runners a, b by whether each is sped up.
    rcases hcases a with ha1 | ha1 <;> rcases hcases b with hb1 | hb1
    -- Neither sped up: a = b.
    · rw [ha1, hb1, one_mul, one_mul] at hab
      exact hab
    -- Only one sped up: the sped-up speed is above n, the other below. Contradiction.
    · rw [ha1, one_mul] at hab
      have := (hbig b hb.1 hb.2 hb1).1
      linarith
    · rw [hb1, one_mul] at hab
      have := (hbig a ha.1 ha.2 ha1).1
      linarith
    -- Both sped up: the multipliers must agree (the difference times n is small),
    · obtain ⟨_, ha2, ha3⟩ := hbig a ha.1 ha.2 ha1
      obtain ⟨_, hb2, hb3⟩ := hbig b hb.1 hb.2 hb1
      have hkey : (mult a - mult b) * (n : ℤ) =
          mult a * ((n : ℤ) - a) - mult b * ((n : ℤ) - b) := by linear_combination hab
      have hm : mult a = mult b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have h' : (mult a - mult b) * (n : ℤ) ≤ -1 * (n : ℤ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith
        · have h' : 1 * (n : ℤ) ≤ (mult a - mult b) * (n : ℤ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith
      -- and then a = b.
      rw [hm] at hab
      exact mul_left_cancel₀ (by have := hmult b; omega) hab
  -- n − 1 runners,
  have hcardI : (Finset.Icc (1 : ℤ) ((n : ℤ) - 1)).card = n - 1 := by
    rw [Int.card_Icc]
    have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ (n : ℤ) - 1 + 1 - 1 by omega)
    omega
  -- so n − 1 distinct speeds.
  have hcard : (multi_accelerated n mult).card = n - 1 := by
    unfold multi_accelerated
    rw [Finset.card_image_of_injOn hinj, hcardI]
  refine ⟨hcard, ⟨by omega, fun v hv => ?_⟩, ?_⟩
  · -- lonely at the time 1 / n
    rw [hcard, Nat.sub_add_cancel (by omega), hF n (v * 1) (by omega), mul_one]
    intro hdiv
    unfold multi_accelerated at hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_Icc] at hj
    -- A speed not sped up is between 1 and n − 1;
    rcases hcases j with hj1 | hj1
    · rw [hj1, one_mul] at hdiv
      have := Int.le_of_dvd (by linarith) hdiv
      linarith
    -- a sped-up speed j would make n divide mult(j)(n − j), which is positive and below n.
    · obtain ⟨_, hj2, hj3⟩ := hbig j hj.1 hj.2 hj1
      have h2 : (n : ℤ) ∣ mult j * ((n : ℤ) - j) := by
        have : mult j * ((n : ℤ) - j) = (n : ℤ) * mult j - mult j * j := by ring
        rw [this]
        exact dvd_sub (dvd_mul_right _ _) hdiv
      have := Int.le_of_dvd hj2 h2
      linarith
  · -- never strictly lonely: speed the runners up one at a time
    -- Stage t: the runners up to t have been sped up.
    have hstage := stages_never_strictly_lonely n mult hn hrun hcases hlarge heven
    -- the last stage is the whole set
    apply never_strictly_lonely_mono n _ (hstage (n - 1) le_rfl)
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    unfold multi_accelerated
    refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
    have hj2 := (Finset.mem_Icc.mp hj).2
    unfold stage_value
    split_ifs with h
    · rfl
    · exfalso
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h
      omega

/-- **Corollary: one sped-up runner** (Goddyn and Wong, Theorem 2.1, sufficiency of the blocked-run
condition). If the numbers from `n - r` to `m * (n - r) - 1` are all blocked by the wheels of `r`,
then the consecutive speeds `1, …, n - 1` with `r` replaced by `m * r` are `n - 1` distinct speeds,
lonely at the time `1 / n`, and never strictly lonely. This is `several_acceleration_tight` with
every other multiplier equal to 1. -/
theorem single_acceleration_tight (hF : RNS.FieldSizeTimes.field_size_far_iff) {n : ℕ} {r m : ℤ}
    (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ (n : ℤ) - 1) (hm : 2 ≤ m)
    (hrun : blocked_run r ((n : ℤ) - r) (m * ((n : ℤ) - r) - 1)) :
    (insert (m * r) ((Finset.Icc (1 : ℤ) ((n : ℤ) - 1)).erase r)).card = n - 1 ∧
      lonely_at (insert (m * r) ((Finset.Icc (1 : ℤ) ((n : ℤ) - 1)).erase r)) n 1 ∧
      never_strictly_lonely n (insert (m * r) ((Finset.Icc (1 : ℤ) ((n : ℤ) - 1)).erase r)) := by
  -- The set is the consecutive speeds with multiplier m at r and 1 elsewhere.
  have hset : multi_accelerated n (fun j => if j = r then m else 1)
      = insert (m * r) ((Finset.Icc (1 : ℤ) ((n : ℤ) - 1)).erase r) := by
    unfold multi_accelerated
    ext v
    rw [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases h : j = r
      · left
        simp only [h, if_true]
      · right
        simp only [if_neg h, one_mul]
        exact ⟨h, hj⟩
    · rintro (h | ⟨hne, hv⟩)
      · exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrn⟩, by simp only [if_true]; exact h.symm⟩
      · exact ⟨v, hv, by simp only [if_neg hne, one_mul]⟩
  rw [← hset]
  refine several_acceleration_tight_step hF n _ hn (fun j => ?_) (fun s _ _ hs => ?_)
  · show 1 ≤ if j = r then m else 1
    split_ifs <;> omega
  -- Only r is sped up, and its run is blocked.
  · have hsr : s = r := by
      by_contra h
      have hs2 : (2 : ℤ) ≤ if s = r then m else 1 := hs
      rw [if_neg h] at hs2
      omega
    simp only [hsr, if_true]
    exact hrun

end RNS.TightFromBlockedRun

#print axioms RNS.TightFromBlockedRun.accelerated_large_holds
#print axioms RNS.TightFromBlockedRun.accelerated_even_holds
#print axioms RNS.TightFromBlockedRun.several_acceleration_tight_step

#print axioms RNS.TightFromBlockedRun.consecutive_covered_holds
#print axioms RNS.TightFromBlockedRun.blocked_run_short_holds
#print axioms RNS.TightFromBlockedRun.one_step_replacement_holds
#print axioms RNS.TightFromBlockedRun.single_acceleration_tight
