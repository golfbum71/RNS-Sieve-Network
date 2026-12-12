/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrocardPhases.Conclusions
import RNSNetwork.Nodes.UnitSquares24.Conclusions
import RNSNetwork.Nodes.Sawtooth.Conclusions
import RNSNetwork.Nodes.PrimeGapCMS.Conclusions
import Mathlib.Tactic

/-!
# Proofs for BrocardPhases

Built clean by `lake build RNSSolutions` on 2026-12-02; `#print axioms` shows only
`propext`, `Classical.choice`, `Quot.sound`.

The hit rule, the residue condition and the square-offset rule are read on
the wheel of `q` (`ZMod q`). The slot classes take `UnitSquares24`'s
`prime_sq_mod_24` as a hypothesis. The collision floor uses the smallest prime
factor of the remaining factor.

The Step C identity takes `Sawtooth`'s `legendre_count` as a hypothesis:
the window's survivors of every prime up to the base prime are its primes,
Legendre's count at both ends gives a signed sum of quotients, each quotient
is the number minus its remainder over the divisor, and the signed sum of the
reciprocals of the products is the product of one minus each reciprocal.
-/

namespace RNS.BrocardPhases

/-- The claim `hit_rule`. -/
theorem hit_rule_holds : hit_rule := by
  intro q d k
  -- Work on the wheel q, where q is 0, so (q + d)² is d².
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  simp

/-- The claim `residue_condition`. -/
theorem residue_condition_holds : residue_condition := by
  intro q p k _hq hdvd
  -- On the wheel q, p² + k is 0,
  have h0 : ((p ^ 2 + k : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h0
  -- so −k = p², a square.
  exact ⟨(p : ZMod q), by linear_combination (-1 : ZMod q) * h0⟩

/-- The claim `residue_legendre`. -/
theorem residue_legendre_holds : residue_legendre := by
  intro q _ p k hdvd hk
  -- −k is a square on the wheel,
  have hsq := residue_condition_holds q p k Fact.out hdvd
  -- and it is not 0 there (q does not divide k),
  have hne : ((-(k : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h
    push_cast at h
    rw [neg_eq_zero] at h
    exact hk ((ZMod.natCast_eq_zero_iff _ _).mp h)
  -- so its Legendre symbol is 1.
  rw [legendreSym.eq_one_iff (p := q) hne]
  push_cast
  exact hsq

/-- The claim `two_square_slots`. -/
theorem two_square_slots_holds : two_square_slots := by
  intro q p j hq h4 hdvd
  have : Fact q.Prime := ⟨hq⟩
  -- On the wheel q, p² + j² = 0.
  have h0 : ((p ^ 2 + j ^ 2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h0
  -- j must be 0 on the wheel: otherwise p² = −j² would make −1 a square, impossible when q leaves 3
  -- on division by 4.
  have hj : (j : ZMod q) = 0 := by
    by_contra hne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := (p : ZMod q)) hne
      (by linear_combination h0) h4
  -- So q divides j,
  have hjd : q ∣ j := (ZMod.natCast_eq_zero_iff _ _).mp hj
  refine ⟨?_, hjd⟩
  -- then p² is 0 on the wheel, so q divides p.
  have hp0 : ((p ^ 2 : ℕ) : ZMod q) = 0 := by
    rw [hj] at h0
    push_cast
    linear_combination h0
  exact hq.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ _).mp hp0)

/-- The claim `slot_classes`, from `UnitSquares24` (p² leaves 1 on division by 24). -/
theorem slot_classes_step (h : RNS.UnitSquares24.prime_sq_mod_24) : slot_classes := by
  intro p k hp h5
  -- p² leaves 1 on division by 24; the rest is arithmetic on remainders.
  have h1 := h p hp h5
  generalize p ^ 2 = s at h1 ⊢
  omega

/-- The claim `slot_mod_24`, from `UnitSquares24`. -/
theorem slot_mod_24_step (h : RNS.UnitSquares24.prime_sq_mod_24) : slot_mod_24 := by
  intro p k hp h5
  -- p² leaves 1 on division by 24; the rest is arithmetic on remainders.
  have h1 := h p hp h5
  generalize p ^ 2 = s at h1 ⊢
  omega

/-- The claim `collision_floor`. -/
theorem collision_floor_holds : collision_floor := by
  intro p N q₁ q₂ m _hq₁ h1 h2 hmin hlow hhigh
  -- q₁ q₂ ≤ p²,
  have hprod : q₁ * q₂ ≤ p ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul h1 h2
  -- so m is not 1 (the slot is above p²),
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hlow
    exact absurd hlow (not_lt.mpr hprod)
  -- and not 0.
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hlow
  -- The smallest prime factor of m is at least q₁, so m ≥ q₁.
  have hq : q₁ ≤ m :=
    le_trans (hmin _ (Nat.minFac_prime hm1) (Nat.minFac_dvd m))
      (Nat.minFac_le (Nat.pos_of_ne_zero hm0))
  -- So q₁² q₂ ≤ q₁ q₂ m < N.
  calc q₁ * q₁ * q₂ = q₁ * q₂ * q₁ := by ring
    _ ≤ q₁ * q₂ * m := Nat.mul_le_mul le_rfl hq
    _ < N := hhigh

/-- The survivors of the primes up to `p` from 1 to `P` squared minus 1 are
those from 1 to `p` squared together with the primes of the window. -/
private lemma window_eq (p P : ℕ) (hp : p.Prime) (hpP : p < P)
    (hgap : ∀ r : ℕ, r.Prime → r < P → r ≤ p) :
    (survivors_upto (small_primes p) (P ^ 2 - 1)).card
      = (survivors_upto (small_primes p) (p ^ 2)).card + window_primes p P := by
  -- p² < P², and p ≤ p².
  have hlt : p ^ 2 < P ^ 2 := by gcongr
  have hle : p ^ 2 ≤ P ^ 2 - 1 := by omega
  have hpp : p ≤ p ^ 2 := le_self_pow hp.one_lt.le two_ne_zero
  have hp2 := hp.two_le
  -- Split the survivors up to P² − 1 at p².
  rw [← Finset.card_filter_add_card_filter_not
    (s := survivors_upto (small_primes p) (P ^ 2 - 1)) (fun n => n ≤ p ^ 2)]
  congr 1
  -- Those up to p² are the survivors up to p².
  · congr 1
    ext n
    simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨h1, le_trans h2 hle⟩, h3⟩, h2⟩
  -- Those above p² are the window's primes:
  · unfold window_primes
    have hmem : ∀ q : ℕ, q ∈ small_primes p ↔ q ≤ p ∧ q.Prime := by
      intro q
      unfold small_primes
      rw [Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩
    congr 1
    ext n
    simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo, not_le]
    constructor
    -- a survivor in the window has no prime factor up to p, and none between p and P (there are no
    -- primes there),
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨h4, by omega⟩, ?_⟩
      -- so if it were composite, its smallest prime factor (below P) would divide it.
      -- Contradiction.
      by_contra hnp
      have hn1 : n ≠ 1 := by omega
      have hmp := Nat.minFac_prime hn1
      have hsq := Nat.minFac_sq_le_self (by omega) hnp
      have hlt' : n.minFac < P := by
        by_contra hc
        have := Nat.pow_le_pow_left (not_lt.mp hc) 2
        omega
      exact h3 _ ((hmem _).mpr ⟨hgap _ hmp hlt', hmp⟩) (Nat.minFac_dvd n)
    -- Conversely, a prime in the window is not divisible by any smaller prime.
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, h1⟩
      intro q hq hqn
      obtain ⟨hq1, hq2⟩ := (hmem q).mp hq
      rcases h3.eq_one_or_self_of_dvd q hqn with rfl | rfl
      · exact Nat.not_prime_one hq2
      · omega

/-- A quotient rounded down, as a rational: the number minus its remainder,
over the divisor. -/
private lemma div_cast (x n : ℕ) (hn : n ≠ 0) :
    ((x / n : ℕ) : ℚ) = ((x : ℚ) - ((x % n : ℕ) : ℚ)) / (n : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h' : (n : ℚ) * ((x / n : ℕ) : ℚ) + ((x % n : ℕ) : ℚ) = (x : ℚ) := by
    exact_mod_cast Nat.div_add_mod x n
  rw [eq_div_iff hn']
  linear_combination h'

/-- The product of one minus each reciprocal is the signed sum, over the
sets, of one over the product of the set. -/
private lemma prod_one_sub (W : Finset ℕ) :
    ∏ q ∈ W, (1 - 1 / (q : ℚ))
      = ∑ S ∈ W.powerset, (-1 : ℚ) ^ S.card / ((S.prod id : ℕ) : ℚ) := by
  have h := Finset.prod_add (fun q : ℕ => (-1 : ℚ) / (q : ℚ)) (fun _ => (1 : ℚ)) W
  simp only [Finset.prod_const_one, mul_one] at h
  rw [show (∏ q ∈ W, (1 - 1 / (q : ℚ))) = ∏ q ∈ W, ((-1 : ℚ) / (q : ℚ) + 1) from
    Finset.prod_congr rfl (fun q _ => by ring), h]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.prod_div_distrib, Finset.prod_const]
  simp [Nat.cast_prod]

/-- The claim `step_c_identity`, from Legendre's exact count in `Sawtooth`. -/
theorem step_c_identity_step (h : RNS.Sawtooth.legendre_count) : step_c_identity := by
  intro p P hp hpP hgap
  -- The wheels are primes, so no product of a set of them is 0.
  have hWp : ∀ q ∈ small_primes p, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have hnz : ∀ S ∈ (small_primes p).powerset, S.prod id ≠ 0 := by
    intro S hS
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    exact (hWp q (Finset.mem_powerset.mp hS hq)).ne_zero
  have hlt : p ^ 2 < P ^ 2 := by gcongr
  have hle : p ^ 2 ≤ P ^ 2 - 1 := by omega
  -- Legendre's count at P² − 1 and at p²,
  have hw := window_eq p P hp hpP hgap
  have hB := h (small_primes p) (P ^ 2 - 1) hWp
  have hA := h (small_primes p) (p ^ 2) hWp
  -- their difference is the window's primes, as a signed sum over sets of rounded-down quotients,
  have hZ : (window_primes p P : ℤ) = ∑ S ∈ (small_primes p).powerset,
      (-1 : ℤ) ^ S.card * ((((P ^ 2 - 1) / S.prod id : ℕ) : ℤ) - ((p ^ 2 / S.prod id : ℕ) : ℤ)) := by
    have hd : (window_primes p P : ℤ)
        = ((survivors_upto (small_primes p) (P ^ 2 - 1)).card : ℤ)
          - ((survivors_upto (small_primes p) (p ^ 2)).card : ℤ) := by
      rw [hw]; push_cast; ring
    rw [hd, hB, hA, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun S _ => by ring)
  -- also as a rational.
  have hQ : (window_primes p P : ℚ) = ∑ S ∈ (small_primes p).powerset,
      (-1 : ℚ) ^ S.card * ((((P ^ 2 - 1) / S.prod id : ℕ) : ℚ) - ((p ^ 2 / S.prod id : ℕ) : ℚ)) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hZ
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_sub, Int.cast_natCast] at this
    exact this
  rw [hQ]
  -- Expand the main term as a signed sum over sets,
  unfold main_term phase_error
  rw [prod_one_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  -- and write each rounded-down quotient as the exact quotient minus its remainder.
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hn := hnz S hS
  rw [div_cast _ _ hn, div_cast _ _ hn, Nat.cast_sub hle]
  ring

/-- The claim `brocard_at_iff`, from the exact identity. -/
theorem brocard_at_iff_step (h : RNS.Sawtooth.legendre_count) : brocard_at_iff := by
  intro p P hp hpP hgap
  have hid := step_c_identity_step h p P hp hpP hgap
  -- Rearranging the identity in both directions.
  constructor
  · intro h4
    have : (4 : ℚ) ≤ (window_primes p P : ℚ) := by exact_mod_cast h4
    linarith
  · intro hE
    have : (4 : ℚ) ≤ (window_primes p P : ℚ) := by linarith
    exact_mod_cast this

/-- Large-gap windows: four starting points a little more than the cited
bound apart, each with a prime within the bound, all inside the window. -/
theorem large_gap_windows_step (hcms : RNS.PrimeGapCMS.cms_prime_gap)
    (hrh : RNS.AlpogeRH.riemann_hypothesis) : large_gap_windows := by
  intro p P hp hpP hlen
  -- The cited gap bound (conditional on the Riemann hypothesis).
  have hc := hcms hrh
  have hp2 := hp.two_le
  have hP1 : (1 : ℝ) ≤ (P : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
    nlinarith
  -- h is the gap length 22/25 × P × log P².
  set h : ℝ := (22 / 25 : ℝ) * P * Real.log ((P : ℝ) ^ 2) with hh
  have h0 : 0 ≤ h :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg P)) (Real.log_nonneg hP1)
  have hsq : p ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hpP.le 2
  -- The window is longer than 4h + 4.
  have hlen' : 4 * h + 4 < (P : ℝ) ^ 2 - (p : ℝ) ^ 2 := by
    rw [Nat.cast_sub hsq] at hlen
    push_cast at hlen
    exact hlen
  have hp4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    nlinarith
  -- every start from 4 up to `P` squared has a prime within `h`
  have step : ∀ x : ℝ, 4 ≤ x → x ≤ (P : ℝ) ^ 2 →
      ∃ q : ℕ, q.Prime ∧ x ≤ q ∧ (q : ℝ) ≤ x + h := by
    intro x hx4 hxP
    obtain ⟨q, hq, h1, h2⟩ := hc x hx4
    refine ⟨q, hq, h1, h2.trans ?_⟩
    have hs : Real.sqrt x ≤ P := by
      rw [show (P : ℝ) = Real.sqrt ((P : ℝ) ^ 2) from
        (Real.sqrt_sq (Nat.cast_nonneg P)).symm]
      exact Real.sqrt_le_sqrt hxP
    have hl : Real.log x ≤ Real.log ((P : ℝ) ^ 2) := Real.log_le_log (by linarith) hxP
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hm : Real.sqrt x * Real.log x ≤ (P : ℝ) * Real.log ((P : ℝ) ^ 2) :=
      mul_le_mul hs hl hl0 (Nat.cast_nonneg P)
    have hb : 22 / 25 * Real.sqrt x * Real.log x ≤ h := by
      rw [hh, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (by norm_num)
    linarith
  -- Four starting points, h + 1 apart, each with a prime within h.
  obtain ⟨q0, hq0, a0, b0⟩ := step ((p : ℝ) ^ 2 + 1) (by linarith) (by linarith)
  obtain ⟨q1, hq1, a1, b1⟩ := step ((p : ℝ) ^ 2 + h + 2) (by linarith) (by linarith)
  obtain ⟨q2, hq2, a2, b2⟩ := step ((p : ℝ) ^ 2 + 2 * h + 3) (by linarith) (by linarith)
  obtain ⟨q3, hq3, a3, b3⟩ := step ((p : ℝ) ^ 2 + 3 * h + 4) (by linarith) (by linarith)
  -- The four primes are in increasing order and all in the window,
  have l0 : p ^ 2 < q0 := by
    have : ((p ^ 2 : ℕ) : ℝ) < q0 := by push_cast; linarith
    exact_mod_cast this
  have l01 : q0 < q1 := by exact_mod_cast (show (q0 : ℝ) < q1 by linarith)
  have l12 : q1 < q2 := by exact_mod_cast (show (q1 : ℝ) < q2 by linarith)
  have l23 : q2 < q3 := by exact_mod_cast (show (q2 : ℝ) < q3 by linarith)
  have l3 : q3 < P ^ 2 := by
    have : (q3 : ℝ) < ((P ^ 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- so they are four distinct primes of the window.
  have hsub : ({q0, q1, q2, q3} : Finset ℕ) ⊆ (Finset.Ioo (p ^ 2) (P ^ 2)).filter Nat.Prime := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rw [Finset.mem_filter, Finset.mem_Ioo]
    rcases hn with rfl | rfl | rfl | rfl
    · exact ⟨⟨l0, by omega⟩, hq0⟩
    · exact ⟨⟨by omega, by omega⟩, hq1⟩
    · exact ⟨⟨by omega, by omega⟩, hq2⟩
    · exact ⟨⟨by omega, l3⟩, hq3⟩
  have hcard : ({q0, q1, q2, q3} : Finset ℕ).card = 4 := by
    have h23 : ({q2, q3} : Finset ℕ).card = 2 := Finset.card_pair_eq_two_iff.mpr (by omega)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, h23]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  unfold window_primes
  calc 4 = ({q0, q1, q2, q3} : Finset ℕ).card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

/-! ### The same count on the 6n±1 tracks -/

/-- Six numbers in a row hold exactly one with each remainder on division by
6, so `6 * j` numbers in a row hold `j`. -/
private lemma block_count (c r : ℕ) (hr : r < 6) : ∀ j : ℕ,
    ((Finset.Ico c (c + 6 * j)).filter (fun m => m % 6 = r)).card = j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have e : c + 6 * (j + 1) = c + 6 * j + 6 := by ring
    have hone : (Finset.Ico (c + 6 * j) (c + 6 * j + 6)).filter (fun m => m % 6 = r)
        = {c + 6 * j + (r + 6 - (c + 6 * j) % 6) % 6} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor <;> intro h <;> omega
    rw [e, ← Finset.Ico_union_Ico_eq_Ico (a := c) (b := c + 6 * j) (c := c + 6 * j + 6)
      (by omega) (by omega), Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih, hone,
      Finset.card_singleton]

/-- The claim `column_slot_count`, from `UnitSquares24`. -/
theorem column_slot_count_step (h : RNS.UnitSquares24.prime_sq_mod_24) : column_slot_count := by
  intro p P hp hP h5 hpP
  -- p² and P² both leave 1 on division by 24 (so on division by 6),
  have ha := h p hp h5
  have hb := h P hP (by omega)
  have hlt : p ^ 2 < P ^ 2 := by gcongr
  -- so P² = p² + 6j.
  obtain ⟨j, hj⟩ : ∃ j, P ^ 2 = p ^ 2 + 6 * j := ⟨(P ^ 2 - p ^ 2) / 6, by omega⟩
  have hjv : (P ^ 2 - p ^ 2) / 6 = j := by omega
  have hj1 : 1 ≤ j := by omega
  -- Count the numbers leaving 5 and 1 on division by 6 in the 6j numbers after p².
  have hcount := block_count (p ^ 2 + 1) 5 (by norm_num) j
  have hcount1 := block_count (p ^ 2 + 1) 1 (by norm_num) j
  rw [hjv]
  unfold column_slots
  constructor
  -- 6n − 1 track: exactly j.
  · rw [← hcount]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico]
    constructor <;> intro h' <;> omega
  -- 6n + 1 track: the j includes P² itself, which is not in the window, so j − 1.
  · have hins : (Finset.Ico (p ^ 2 + 1) (p ^ 2 + 1 + 6 * j)).filter (fun m => m % 6 = 1)
        = insert (P ^ 2) ((Finset.Ioo (p ^ 2) (P ^ 2)).filter (fun m => m % 6 = 1)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico, Finset.mem_insert]
      constructor <;> intro h' <;> omega
    have hnot : P ^ 2 ∉ (Finset.Ioo (p ^ 2) (P ^ 2)).filter (fun m => m % 6 = 1) := by
      simp
    rw [hins, Finset.card_insert_of_notMem hnot] at hcount1
    omega

/-- The claim `empty_set_hits`. -/
theorem empty_set_hits_holds : empty_set_hits := by
  intro p P r hpP
  have hlt : p ^ 2 < P ^ 2 := by gcongr
  unfold column_hits column_slots
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioo, Nat.div_one, one_mul]
  constructor <;> intro h' <;> omega

/-- The claim `window_two_columns`. -/
theorem window_two_columns_holds : window_two_columns := by
  intro p P hp
  have h4 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
  unfold window_primes column_primes
  -- Split the window's primes by whether they leave 1 on division by 6.
  rw [← Finset.card_filter_add_card_filter_not
    (s := (Finset.Ioo (p ^ 2) (P ^ 2)).filter Nat.Prime) (fun k => k % 6 = 1)]
  congr 1
  -- Those leaving 1 are the 6n + 1 primes.
  · congr 1
    ext k
    simp only [Finset.mem_filter]
    tauto
  -- The rest leave 5: a prime above 4 is not divisible by 2 or 3.
  · congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hk⟩, h6⟩
      refine ⟨⟨h1, h2⟩, hk, ?_⟩
      have n2 : ¬ 2 ∣ k := fun hd => by
        rcases hk.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
      have n3 : ¬ 3 ∣ k := fun hd => by
        rcases hk.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
      omega
    · rintro ⟨⟨h1, h2⟩, hk, h6⟩
      exact ⟨⟨⟨h1, h2⟩, hk⟩, by omega⟩

/-- In the window, surviving every prime up to the base prime is being prime. -/
private lemma window_survivor_iff (p P : ℕ) (hp : p.Prime)
    (hgap : ∀ r : ℕ, r.Prime → r < P → r ≤ p) (n : ℕ) (h1 : p ^ 2 < n) (h2 : n < P ^ 2) :
    (∀ q ∈ small_primes p, ¬ q ∣ n) ↔ n.Prime := by
  have hpp : p ≤ p ^ 2 := le_self_pow hp.one_lt.le two_ne_zero
  have hp2 := hp.two_le
  have hmem : ∀ q : ℕ, q ∈ small_primes p ↔ q ≤ p ∧ q.Prime := by
    intro q
    unfold small_primes
    rw [Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩
  -- Two directions.
  constructor
  -- A survivor that is composite has a smallest prime factor below P, so up to p. Contradiction.
  · intro h3
    by_contra hnp
    have hn1 : n ≠ 1 := by omega
    have hmp := Nat.minFac_prime hn1
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hlt' : n.minFac < P := by
      by_contra hc
      have := Nat.pow_le_pow_left (not_lt.mp hc) 2
      omega
    exact h3 _ ((hmem _).mpr ⟨hgap _ hmp hlt', hmp⟩) (Nat.minFac_dvd n)
  -- A prime is not divisible by any smaller prime.
  · intro h3 q hq hqn
    obtain ⟨hq1, hq2⟩ := (hmem q).mp hq
    rcases h3.eq_one_or_self_of_dvd q hqn with rfl | rfl
    · exact Nat.not_prime_one hq2
    · omega

/-- The track's survivors up to `P` squared minus 1 are those up to `p`
squared together with the track's primes in the window. -/
private lemma window_col_eq (p P r : ℕ) (hp : p.Prime) (hpP : p < P)
    (hgap : ∀ q : ℕ, q.Prime → q < P → q ≤ p) :
    (column_survivors_upto (small_primes p) r (P ^ 2 - 1)).card
      = (column_survivors_upto (small_primes p) r (p ^ 2)).card + column_primes p P r := by
  have hlt : p ^ 2 < P ^ 2 := by gcongr
  have hle : p ^ 2 ≤ P ^ 2 - 1 := by omega
  -- Split at p², as for the whole window.
  rw [← Finset.card_filter_add_card_filter_not
    (s := column_survivors_upto (small_primes p) r (P ^ 2 - 1)) (fun n => n ≤ p ^ 2)]
  congr 1
  · congr 1
    ext n
    simp only [column_survivors_upto, survivors_upto, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1, _⟩, h3⟩, h5⟩, h4⟩
      exact ⟨⟨⟨h1, h4⟩, h3⟩, h5⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h5⟩
      exact ⟨⟨⟨⟨h1, le_trans h2 hle⟩, h3⟩, h5⟩, h2⟩
  · unfold column_primes
    congr 1
    ext n
    simp only [column_survivors_upto, survivors_upto, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Ioo, not_le]
    constructor
    · rintro ⟨⟨⟨⟨_, h2⟩, h3⟩, h5⟩, h4⟩
      exact ⟨⟨h4, by omega⟩, (window_survivor_iff p P hp hgap n h4 (by omega)).mp h3, h5⟩
    · rintro ⟨⟨h1, h2⟩, h3, h5⟩
      exact ⟨⟨⟨⟨by omega, by omega⟩, (window_survivor_iff p P hp hgap n h1 h2).mpr h3⟩, h5⟩, h1⟩

/-- Counting a filter from 1 to `X` splits at `Y` into the part up to `Y` and
the part above it. -/
private lemma icc_split (φ : ℕ → Prop) [DecidablePred φ] (Y X : ℕ) (h : Y ≤ X) :
    ((Finset.Icc 1 X).filter φ).card
      = ((Finset.Icc 1 Y).filter φ).card + ((Finset.Ioc Y X).filter φ).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := (Finset.Icc 1 X).filter φ) (fun m => m ≤ Y)]
  congr 1
  · congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨h1, le_trans h2 h⟩, h3⟩, h2⟩
  · congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, not_le]
    constructor
    · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h4, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨by omega, h2⟩, h3⟩, h1⟩

/-- The claim `column_step_c`, from the track version of Legendre's count in `Sawtooth`. -/
theorem column_step_c_step (h : RNS.Sawtooth.column_legendre_count) : column_step_c := by
  intro p P r hp h5 hpP hgap hr
  -- The wheels are primes, and 2 and 3 are among them.
  have hWp : ∀ q ∈ small_primes p, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2
  have h2 : 2 ∈ small_primes p :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have h3 : 3 ∈ small_primes p :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_three⟩
  have hlt : p ^ 2 < P ^ 2 := by gcongr
  have hle : p ^ 2 ≤ P ^ 2 - 1 := by omega
  -- The track count at P² − 1 and at p²,
  have hw := window_col_eq p P r hp hpP hgap
  have hB := h (small_primes p) r (P ^ 2 - 1) hWp h2 h3 hr
  have hA := h (small_primes p) r (p ^ 2) hWp h2 h3 hr
  -- their difference is the track's primes, as a signed sum over sets of the wheels from 5 on,
  have hZ : (column_primes p P r : ℤ) = ∑ S ∈ (wheels p).powerset,
      (-1 : ℤ) ^ S.card * (column_hits p P r (S.prod id) : ℤ) := by
    have hd : (column_primes p P r : ℤ)
        = ((column_survivors_upto (small_primes p) r (P ^ 2 - 1)).card : ℤ)
          - ((column_survivors_upto (small_primes p) r (p ^ 2)).card : ℤ) := by
      rw [hw]; push_cast; ring
    rw [hd, hB, hA, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    -- (split each count at p²).
    rw [icc_split _ _ _ (Nat.div_le_div_right hle)]
    unfold column_hits
    push_cast
    ring
  -- Also as a rational.
  have hQ : (column_primes p P r : ℚ) = ∑ S ∈ (wheels p).powerset,
      (-1 : ℚ) ^ S.card * (column_hits p P r (S.prod id) : ℚ) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hZ
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast] at this
    exact this
  rw [hQ]
  -- Expand the main term as a signed sum over sets.
  unfold column_main column_error
  rw [prod_one_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  ring

/-- The claim `brocard_at_iff_columns`. -/
theorem brocard_at_iff_columns_step (h : RNS.Sawtooth.column_legendre_count) :
    brocard_at_iff_columns := by
  intro p P hp h5 hpP hgap
  -- The exact identity on each track,
  have h1 := column_step_c_step h p P 1 hp h5 hpP hgap (Or.inl rfl)
  have h5' := column_step_c_step h p P 5 hp h5 hpP hgap (Or.inr rfl)
  -- and the window's primes are the two tracks' primes added.
  have hsum := window_two_columns_holds p P hp
  have hQ : (window_primes p P : ℚ) = (column_primes p P 1 : ℚ) + (column_primes p P 5 : ℚ) := by
    exact_mod_cast hsum
  -- Rearranging in both directions.
  constructor
  · intro h4
    have : (4 : ℚ) ≤ (window_primes p P : ℚ) := by exact_mod_cast h4
    linarith
  · intro hE
    have : (4 : ℚ) ≤ (window_primes p P : ℚ) := by linarith
    exact_mod_cast this

end RNS.BrocardPhases

#print axioms RNS.BrocardPhases.hit_rule_holds
#print axioms RNS.BrocardPhases.residue_condition_holds
#print axioms RNS.BrocardPhases.residue_legendre_holds
#print axioms RNS.BrocardPhases.two_square_slots_holds
#print axioms RNS.BrocardPhases.collision_floor_holds
#print axioms RNS.BrocardPhases.empty_set_hits_holds
#print axioms RNS.BrocardPhases.window_two_columns_holds
