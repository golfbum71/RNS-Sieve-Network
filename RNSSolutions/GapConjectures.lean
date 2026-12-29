/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push               -- `push Not`
import RNSNetwork.Nodes.GapConjectures.Conclusions

/-!
# Proofs for GapConjectures

Rests on no other node. Parts 1–5 follow `rns_open_conjectures.lean`, Parts 1–5,
with `brocard_blocked` written as the identical `legendre_blocked`; Part 6
(Brocard from Oppermann) is new here, not from the source. Classical decidability is opened file-wide,
exactly as in the source and in this node's `Conclusions.lean`.
-/

open scoped Classical

namespace RNS.GapConjectures

/-! ## Part 1: Legendre from the survivor bound -/

/-- **Key.** A composite number y ≥ 2 below (m + 1)² is divisible by a prime at most m: its smallest
prime factor squared is at most y (Mathlib's `Nat.minFac_sq_le_self`), so that factor is at most m. -/
private theorem composite_below_succ_sq_is_blocked (m y : Nat) (hy0 : 2 ≤ y)
    (hylt : y < (m + 1) ^ 2) (hcomp : ¬ y.Prime) : legendre_blocked m y := by
  have hsq : y.minFac ^ 2 ≤ y := Nat.minFac_sq_le_self (by omega) hcomp
  have hle : y.minFac ≤ m := by
    by_contra hcon
    push Not at hcon
    have := Nat.pow_le_pow_left (show m + 1 ≤ y.minFac by omega) 2
    linarith
  exact ⟨y.minFac, Nat.minFac_prime (by omega), hle, Nat.minFac_dvd y⟩

/-- The claim `legendre_of_window_bound`. -/
theorem legendre_of_window_bound_holds : legendre_of_window_bound := by
  unfold legendre_of_window_bound legendre_conjecture
  -- Take n ≥ 1. The bound gives an unblocked number among n² + 1, …, n² + 2n.
  intro H n hn
  obtain ⟨i, hi_lt, hi_not_blocked⟩ := H n hn
  have hn1sq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  -- That number lies above n²
  have hx1 : n ^ 2 < n ^ 2 + 1 + i := by linarith
  -- and below (n + 1)².
  have hx2 : n ^ 2 + 1 + i < (n + 1) ^ 2 := by
    rw [hn1sq]
    linarith
  refine ⟨n ^ 2 + 1 + i, ?_, hx1, hx2⟩
  -- If it were composite, the Key lemma would block it. So it is prime.
  by_contra hxp
  exact hi_not_blocked (composite_below_succ_sq_is_blocked n (n ^ 2 + 1 + i) (by linarith) hx2 hxp)

/-! ## Part 2: Brocard from the four-survivor bound -/

/-- **Key.** A composite number from p² up to below q² (p, q consecutive primes) is divisible by a
prime at most p: the Key lemma gives a prime factor at most q − 1, and no prime lies strictly
between p and q. -/
private theorem composite_in_prime_gap_is_blocked (p q y : Nat) (hpq : consecutive_primes p q)
    (hy1 : p ^ 2 ≤ y) (hy2 : y < q ^ 2) (hcomp : ¬ y.Prime) :
    legendre_blocked p y := by
  obtain ⟨hp_prime, hq_prime, hpq_lt, hnone⟩ := hpq
  have hy0 : 2 ≤ y := by
    have := Nat.pow_le_pow_left hp_prime.two_le 2
    linarith
  have hq1 : q - 1 + 1 = q := by have := hq_prime.two_le; omega
  obtain ⟨r, hr, hrle, hrdvd⟩ :=
    composite_below_succ_sq_is_blocked (q - 1) y hy0 (by rw [hq1]; exact hy2) hcomp
  refine ⟨r, hr, ?_, hrdvd⟩
  by_contra hcon
  push Not at hcon
  exact hnone r hr hcon (by omega)

/-- The claim `brocard_of_four_survivors`. -/
theorem brocard_of_four_survivors_holds : brocard_of_four_survivors := by
  unfold brocard_of_four_survivors brocard_conjecture
  -- Take consecutive primes p < q with p ≥ 3.
  intro H p q hpq hp3
  obtain ⟨hp_prime, hq_prime, hpq_lt, hnone⟩ := hpq
  -- Both are odd,
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hq_odd : q % 2 = 1 := by
    rcases hq_prime.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  -- so q ≥ p + 2, and q² ≥ p² + 4p + 4.
  have hq_ge : p + 2 ≤ q := by omega
  have hqsq : (p + 2) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge 2
  have hqsq' : p ^ 2 + (4 * p + 4) ≤ q ^ 2 := by
    have heq : (p + 2) ^ 2 = p ^ 2 + 4 * p + 4 := by ring
    rw [heq] at hqsq
    omega
  -- Every unblocked number in the stretch of length 4p + 4 above p² is a prime below q² (the Key
  -- lemma above).
  have hsub : (Finset.Ico (p ^ 2) (p ^ 2 + (4 * p + 4))).filter (fun y => ¬ legendre_blocked p y)
      ⊆ (Finset.Ico (p ^ 2) (q ^ 2)).filter Nat.Prime := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ico] at hy ⊢
    obtain ⟨⟨hy1, hy2⟩, hynb⟩ := hy
    have hy2' : y < q ^ 2 := by omega
    refine ⟨⟨hy1, hy2'⟩, ?_⟩
    by_contra hcomp
    exact hynb (composite_in_prime_gap_is_blocked p q y ⟨hp_prime, hq_prime, hpq_lt, hnone⟩
      hy1 hy2' hcomp)
  -- The four-survivor bound gives at least four of them.
  have h4 := H p hp_prime hp3
  exact le_trans h4 (Finset.card_le_card hsub)

/-! ## Part 3: Oppermann from the two-sided survivor bound -/

/-- **Routine.** A composite number between n² − n and n² is blocked by a prime at most n − 1. -/
private theorem composite_in_oppermann_lower_is_blocked (n y : Nat) (hn : 2 ≤ n)
    (hy1 : n ^ 2 - n < y) (hy2 : y < n ^ 2) (hcomp : ¬ y.Prime) :
    legendre_blocked (n - 1) y := by
  have hm1 : (n - 1) + 1 = n := by omega
  have hy2' : y < ((n - 1) + 1) ^ 2 := by rw [hm1]; exact hy2
  have h2n : 2 * n ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul hn (le_refl n)]
  have hy0 : 2 ≤ y := by
    generalize n ^ 2 = X at hy1 h2n
    omega
  exact composite_below_succ_sq_is_blocked (n - 1) y hy0 hy2' hcomp

/-- **Routine.** A composite number between n² and n² + n is blocked by a prime at most n. -/
private theorem composite_in_oppermann_upper_is_blocked (n y : Nat) (hn : 2 ≤ n)
    (hy1 : n ^ 2 < y) (hy2 : y < n ^ 2 + n) (hcomp : ¬ y.Prime) :
    legendre_blocked n y := by
  have hexp : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  have hy2' : y < (n + 1) ^ 2 := by
    rw [hexp]
    generalize n ^ 2 = X at hy2 ⊢
    omega
  have hnn : 1 ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul hn hn]
  have hy0 : 2 ≤ y := by
    generalize n ^ 2 = X at hy1 hnn
    omega
  exact composite_below_succ_sq_is_blocked n y hy0 hy2' hcomp

/-- The claim `oppermann_of_bound`. -/
theorem oppermann_of_bound_holds : oppermann_of_bound := by
  unfold oppermann_of_bound oppermann_conjecture
  -- Take n ≥ 2 and both halves of the bound.
  intro H n hn
  obtain ⟨Hlo, Hhi⟩ := H n hn
  -- Two halves.
  constructor
  -- Lower half: an unblocked number in n² − n + 1, …,
  · obtain ⟨i, hi_lt, hi_nb⟩ := Hlo
    have h2n : 2 * n ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul hn (le_refl n)]
    have hy_lo : n ^ 2 - n < n ^ 2 - n + 1 + i := by omega
    have hy_hi : n ^ 2 - n + 1 + i < n ^ 2 := by
      generalize n ^ 2 = X at h2n ⊢
      omega
    -- is in the lower window, and prime (else blocked).
    refine ⟨n ^ 2 - n + 1 + i, ?_, hy_lo, hy_hi⟩
    by_contra hyp
    exact hi_nb (composite_in_oppermann_lower_is_blocked n (n ^ 2 - n + 1 + i) hn hy_lo hy_hi
      hyp)
  -- Upper half: an unblocked number in n² + 1, …,
  · obtain ⟨i, hi_lt, hi_nb⟩ := Hhi
    have hy_lo : n ^ 2 < n ^ 2 + 1 + i := by omega
    have hy_hi : n ^ 2 + 1 + i < n ^ 2 + n := by omega
    -- is in the upper window, and prime (else blocked).
    refine ⟨n ^ 2 + 1 + i, ?_, hy_lo, hy_hi⟩
    by_contra hyp
    exact hi_nb (composite_in_oppermann_upper_is_blocked n (n ^ 2 + 1 + i) hn hy_lo hy_hi hyp)

/-! ## Part 4: Andrica from Oppermann -/

/-- **Routine.** If p and q are consecutive primes and p′ is a prime above p, then q ≤ p′. -/
private theorem le_of_consecutive {p q p' : Nat} (hnone : ∀ r, r.Prime → p < r → r < q → False)
    (hp' : p'.Prime) (hlt : p < p') : q ≤ p' := by
  by_contra hcon
  push Not at hcon
  exact hnone p' hp' hlt hcon

/-- **Step.** For primes p < q with p in Oppermann's lower window of m and q in its upper window of
m, the gap squared is below 4p (the inequality behind Andrica). -/
private theorem cross_window_LU (m p q : Nat) (hm : 2 ≤ m)
    (hp1 : m ^ 2 - m + 1 ≤ p) (hpq : p < q) (hq2 : q ≤ m ^ 2 + m - 1) :
    (q - p - 1) ^ 2 < 4 * p := by
  -- Write q = p + 1 + g, so the gap minus 1 is g.
  obtain ⟨g, hg⟩ : ∃ g, q = p + 1 + g := ⟨q - p - 1, by omega⟩
  have hgeq : q - p - 1 = g := by omega
  rw [hgeq]
  -- The windows force g + 3 ≤ 2m.
  have hbound : p + g + 2 ≤ m ^ 2 + m := by
    generalize m ^ 2 = X at hp1 hq2
    omega
  have hp1' : m ^ 2 + 1 ≤ p + m := by
    generalize m ^ 2 = X at hp1
    omega
  have hg2m3 : g + 3 ≤ 2 * m := by
    generalize hM : m ^ 2 = M at hbound hp1'
    omega
  -- Write 2m = d + 3, so g ≤ d.
  obtain ⟨d, hd⟩ : ∃ d, d + 3 = 2 * m := ⟨2 * m - 3, by omega⟩
  have hg_le_d : g ≤ d := by omega
  have hsq_g : g ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hg_le_d 2
  -- (d + 3)² = 4m².
  have hd2 : d ^ 2 + 6 * d + 9 = 4 * m ^ 2 := by
    have h1 : (d + 3) ^ 2 = (2 * m) ^ 2 := by rw [hd]
    nlinarith [h1]
  -- And d² < 4p because p > m² − m.
  have hfinal : d ^ 2 < 4 * p := by
    generalize hM : m ^ 2 = M at hp1' hd2
    generalize hD : d ^ 2 = D at hd2 ⊢
    omega
  exact lt_of_le_of_lt hsq_g hfinal

/-- **Step.** The same inequality when p and q both lie in the upper window of m (above m², up to m²
+ 2m). -/
private theorem cross_window_UL (m p q : Nat) (hm : 2 ≤ m)
    (hp1 : m ^ 2 + 1 ≤ p) (hpq : p < q) (hq2 : q ≤ m ^ 2 + 2 * m) :
    (q - p - 1) ^ 2 < 4 * p := by
  -- Write q = p + 1 + g.
  obtain ⟨g, hg⟩ : ∃ g, q = p + 1 + g := ⟨q - p - 1, by omega⟩
  have hgeq : q - p - 1 = g := by omega
  rw [hgeq]
  -- The window forces g + 2 ≤ 2m.
  have hbound : p + g + 1 ≤ m ^ 2 + 2 * m := by
    generalize m ^ 2 = X at hp1 hq2
    omega
  have hg2m2 : g + 2 ≤ 2 * m := by
    generalize hM : m ^ 2 = M at hbound hp1
    omega
  -- Write 2m = d + 2, so g ≤ d.
  obtain ⟨d, hd⟩ : ∃ d, d + 2 = 2 * m := ⟨2 * m - 2, by omega⟩
  have hg_le_d : g ≤ d := by omega
  have hsq_g : g ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hg_le_d 2
  -- (d + 2)² = 4m².
  have hd2 : d ^ 2 + 4 * d + 4 = 4 * m ^ 2 := by
    have h1 : (d + 2) ^ 2 = (2 * m) ^ 2 := by rw [hd]
    nlinarith [h1]
  -- And d² < 4p because p > m².
  have hfinal : d ^ 2 < 4 * p := by
    generalize hM : m ^ 2 = M at hp1 hd2
    generalize hD : d ^ 2 = D at hd2 ⊢
    omega
  exact lt_of_le_of_lt hsq_g hfinal

/-- **Step.** Andrica's inequality when p lies above the square m² but below m² + m: Oppermann at
m + 1 puts the next prime q in the upper window of m. -/
private theorem andrica_below_middle (H : oppermann_conjecture) {m p q : Nat}
    (hnone : ∀ r, r.Prime → p < r → r < q → False) (hpq_lt : p < q)
    (hm2_lt : m ^ 2 < p) (hcase : p < m ^ 2 + m) : (q - p - 1) ^ 2 < 4 * p := by
  have hm_ge2 : 2 ≤ m := by
    by_contra hcon
    push Not at hcon
    interval_cases m <;> omega
  -- Oppermann at m + 1 gives a prime p′ between m² + m and m² + 2m + 1,
  obtain ⟨⟨p', hp'_prime, hp'_lo, hp'_hi⟩, -⟩ := H (m + 1) (by omega)
  have hexp2 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  have hexp : (m + 1) ^ 2 - (m + 1) = m ^ 2 + m := by omega
  rw [hexp] at hp'_lo
  rw [hexp2] at hp'_hi
  -- above p, so q ≤ p′.
  have hq_le_p' := le_of_consecutive hnone hp'_prime (by omega)
  -- Then p and q are in the upper window of m.
  exact cross_window_UL m p q hm_ge2 (by omega) hpq_lt (by omega)

/-- **Step.** Andrica's inequality when p lies above m² + m but below (m + 1)²: Oppermann at m + 1
puts p in its lower window and the next prime q in its upper window. -/
private theorem andrica_above_middle (H : oppermann_conjecture) {m p q : Nat}
    (hnone : ∀ r, r.Prime → p < r → r < q → False) (hpq_lt : p < q)
    (hm2 : p < (m + 1) ^ 2) (hcase' : m ^ 2 + m < p) : (q - p - 1) ^ 2 < 4 * p := by
  have hexp2 : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  have hm_ge2' : 2 ≤ m + 1 := by
    by_contra hcon
    push Not at hcon
    have hm0 : m = 0 := by omega
    rw [hm0] at hm2
    norm_num at hm2
    omega
  -- Oppermann at m + 1 gives a prime p′ between (m + 1)² and (m + 1)² + (m + 1),
  obtain ⟨-, ⟨p', hp'_prime, hp'_lo, hp'_hi⟩⟩ := H (m + 1) hm_ge2'
  rw [hexp2] at hp'_lo hm2
  have hexp3 : (m + 1) ^ 2 + (m + 1) = m ^ 2 + 3 * m + 2 := by ring
  rw [hexp3] at hp'_hi
  -- above p, so q ≤ p′.
  have hq_le_p' := le_of_consecutive hnone hp'_prime (by omega)
  -- Then p is in the lower window of m + 1 and q in its upper window.
  have hp1' : (m + 1) ^ 2 - (m + 1) + 1 ≤ p := by
    rw [hexp2]
    omega
  have hq2' : q ≤ (m + 1) ^ 2 + (m + 1) - 1 := by
    rw [hexp2]
    omega
  exact cross_window_LU (m + 1) p q hm_ge2' hp1' hpq_lt hq2'

/-- The claim `andrica_of_oppermann`. -/
theorem andrica_of_oppermann_holds : andrica_of_oppermann := by
  unfold andrica_of_oppermann andrica_conjecture
  -- Take consecutive primes p < q.
  intro H p q hpq hp3
  obtain ⟨hp_prime, hq_prime, hpq_lt, hnone⟩ := hpq
  -- Place p between consecutive squares m² ≤ p < (m + 1)², with m the integer square root.
  obtain ⟨m, hm1, hm2⟩ : ∃ m : Nat, m ^ 2 ≤ p ∧ p < (m + 1) ^ 2 :=
    ⟨Nat.sqrt p, Nat.sqrt_le' p, Nat.lt_succ_sqrt' p⟩
  -- p is not m² (a prime is not a square),
  have hpm2 : p ≠ m ^ 2 := by
    intro heq
    rcases Nat.lt_or_ge m 2 with hm_small | hm_ge2
    · interval_cases m <;> simp_all
    · exact Nat.not_prime_mul (show m ≠ 1 by omega) (show m ≠ 1 by omega)
        (by rw [← pow_two, ← heq]; exact hp_prime)
  -- and not m² + m = m(m + 1).
  have hpmm : p ≠ m ^ 2 + m := by
    intro heq
    rcases Nat.lt_or_ge m 2 with hm_small | hm_ge2
    · interval_cases m <;> simp_all
    · have hfac : m ^ 2 + m = m * (m + 1) := by ring
      rw [hfac] at heq
      exact Nat.not_prime_mul (show m ≠ 1 by omega) (show m + 1 ≠ 1 by omega)
        (by rw [← heq]; exact hp_prime)
  -- Two cases: p below m² + m, or above it.
  rcases Nat.lt_or_ge p (m ^ 2 + m) with hcase | hcase
  · exact andrica_below_middle H hnone hpq_lt (by omega) hcase
  · exact andrica_above_middle H hnone hpq_lt hm2 (by omega)

/-! ## Part 5: Legendre from Oppermann -/

/-- The claim `legendre_of_oppermann`. -/
theorem legendre_of_oppermann_holds : legendre_of_oppermann := by
  unfold legendre_of_oppermann legendre_conjecture
  intro H n hn
  -- n = 1: 2 lies between 1 and 4.
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    exact ⟨2, Nat.prime_two, by norm_num, by norm_num⟩
  -- n ≥ 2: Oppermann's prime between n² and n² + n is below (n + 1)².
  · obtain ⟨-, ⟨p, hp_prime, hp_lo, hp_hi⟩⟩ := H n hn2
    refine ⟨p, hp_prime, hp_lo, ?_⟩
    have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    rw [hsq]
    generalize n ^ 2 = X at hp_hi ⊢
    omega

end RNS.GapConjectures

#print axioms RNS.GapConjectures.legendre_of_window_bound_holds
#print axioms RNS.GapConjectures.brocard_of_four_survivors_holds
#print axioms RNS.GapConjectures.oppermann_of_bound_holds
#print axioms RNS.GapConjectures.andrica_of_oppermann_holds
#print axioms RNS.GapConjectures.legendre_of_oppermann_holds

namespace RNS.GapConjectures

/-! ## Part 6: Brocard from Oppermann -/

/-- Oppermann at the smaller prime (above its square), at the next number (on
both sides of its square) and at the one after (below its square) gives four
primes, in order, inside the window between the two prime squares. -/
theorem brocard_of_oppermann_holds : brocard_of_oppermann := by
  unfold brocard_of_oppermann brocard_conjecture
  -- Take consecutive primes p < q with p ≥ 3.
  intro H p q hpq hp3
  obtain ⟨hp, hq, hlt, -⟩ := hpq
  -- Both odd, so q ≥ p + 2 and q² ≥ (p + 2)².
  have hpo : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have hqo : q % 2 = 1 := by rcases hq.eq_two_or_odd with h | h <;> omega
  have hq2 : p + 2 ≤ q := by omega
  have hsq : (p + 2) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
  -- Oppermann at p: a prime r1 between p² and p² + p.
  obtain ⟨-, ⟨r1, hr1, hr1a, hr1b⟩⟩ := H p (by omega)
  -- Oppermann at p + 1: r2 below (p + 1)² and r3 above it.
  obtain ⟨⟨r2, hr2, hr2a, hr2b⟩, ⟨r3, hr3, hr3a, hr3b⟩⟩ := H (p + 1) (by omega)
  -- Oppermann at p + 2: r4 below (p + 2)².
  obtain ⟨⟨r4, hr4, hr4a, hr4b⟩, -⟩ := H (p + 2) (by omega)
  have e1 : (p + 1) ^ 2 = p ^ 2 + 2 * p + 1 := by ring
  have e2 : (p + 2) ^ 2 = p ^ 2 + 4 * p + 4 := by ring
  rw [e1] at hr2a hr2b hr3a hr3b
  rw [e2] at hr4a hr4b hsq
  generalize p ^ 2 = X at *
  generalize q ^ 2 = Y at *
  -- All four are primes from p² up to below q²,
  have hsub : ({r1, r2, r3, r4} : Finset ℕ) ⊆ (Finset.Ico X Y).filter Nat.Prime := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, Finset.mem_Ico]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨⟨by omega, by omega⟩, hr1⟩
    · exact ⟨⟨by omega, by omega⟩, hr2⟩
    · exact ⟨⟨by omega, by omega⟩, hr3⟩
    · exact ⟨⟨by omega, by omega⟩, hr4⟩
  -- and they are in increasing order, so there are four distinct ones.
  have hcard : ({r1, r2, r3, r4} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (a := r1) (s := {r2, r3, r4})
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (a := r2) (s := {r3, r4})
        (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_pair (a := r3) (b := r4) (by omega)]
  have := Finset.card_le_card hsub
  rw [hcard] at this
  exact this

end RNS.GapConjectures

#print axioms RNS.GapConjectures.brocard_of_oppermann_holds
