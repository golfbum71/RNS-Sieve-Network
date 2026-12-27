/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.ErdosRankinBound.Conclusions
import RNSNetwork.Nodes.ErdosRankin.Conclusions
import RNSNetwork.Nodes.BandSmoothCount.Conclusions
import RNSNetwork.Nodes.PrimeNumberTheorem.Conclusions
import RNSNetwork.Nodes.MertensTauCeti.Conclusions
import RNSNetwork.Nodes.MertensSecond.Conclusions
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-!
# Proofs for ErdosRankinBound

Built clean by `lake build RNSSolutions` on 2026-12-27; `#print axioms` shows only
the standard three.

Imports claims only. The step takes `ErdosRankin`'s covering, `BandSmoothCount`,
the prime number theorem, Mertens' third theorem (Tau Ceti's limit form) and
Mertens' bound on prime reciprocals as named hypotheses; the arrows are joined
in `RNSSolutions/Assemble.lean`.

Write `L₁ = log x`, `L₂ = log L₁`, `L₃ = log L₂`, and take `x` so large that
`L₃` is at least a constant `A` (at least 60, and past the points from which
the prime number theorem and Mertens' theorem hold to within 5%). The sizes:
`w = ⌊L₁^20⌋`, `U = 10 L₂ / L₃`, `z = e^(L₁ / U)`, `y = ⌊x L₁ L₃ / (1000 L₂²)⌋`.
Then with `V = x / L₁`:

* the primes of the stretch are at most `1.05 y / L₁`;
* the product over the middle wheels is at most `246 L₂² / (L₁ L₃)`;
* so the primes left after the middle wheels are at most `0.26 V`;
* `BandSmoothCount` with `t = log (U/2)` puts the numbers built from the middle
  wheels at most `y / L₁³ ≤ 0.01 V`, since its exponent is at most `−3 L₂`;
* the primes above a quarter of `x` are at least `0.65 V`.

So `ErdosRankin`'s covering applies and blocks the stretch, of length
`y − x ≥ x L₁ L₃ / (4000 L₂²)`.
-/

namespace RNS.ErdosRankinBound

open Filter Topology RNS.ErdosRankin RNS.BandSmoothCount RNS.SmoothNumbers
open RNS.PrimeNumberTheorem RNS.MertensTauCeti RNS.MertensSecond

/-! ### Prime counts -/

/-- **Routine.** Membership in `primes_in` (as in `RNSSolutions/ErdosRankin.lean`). -/
theorem mem_primes_in {lo hi p : ℕ} : p ∈ primes_in lo hi ↔ lo < p ∧ p ≤ hi ∧ p.Prime := by
  unfold primes_in
  rw [Finset.mem_filter, Finset.mem_Ioc, and_assoc]

/-- **Routine.** The primes above `lo` up to `hi` are `π(hi) − π(lo)` in number. -/
theorem primes_in_card {lo hi : ℕ} (h : lo ≤ hi) :
    ((primes_in lo hi).card : ℝ) = (Nat.primeCounting hi : ℝ) - Nat.primeCounting lo := by
  have hsub : Nat.primesLE lo ⊆ Nat.primesLE hi := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨le_trans hp.1 h, hp.2⟩
  have heq : Nat.primesLE hi \ Nat.primesLE lo = primes_in lo hi := by
    ext p
    unfold primes_in
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by by_contra hc; exact h3 ⟨by omega, h2⟩, h1⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h3⟩, fun h' => absurd h'.1 (by omega)⟩
  have h' := Finset.card_sdiff_add_card_eq_card hsub
  rw [heq, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h'
  have h'' : ((primes_in lo hi).card : ℝ) + Nat.primeCounting lo = Nat.primeCounting hi := by
    exact_mod_cast h'
  linarith

/-- **Step.** From the prime number theorem: from some point on, `π(n)` is within 5% of
`n / log n`. -/
theorem pnt_eventually (hpnt : prime_number_theorem) :
    ∃ T : ℝ, ∀ n : ℕ, T ≤ n → 2 ≤ n ∧
      95 / 100 * n / Real.log n ≤ (Nat.primeCounting n : ℝ) ∧
      (Nat.primeCounting n : ℝ) ≤ 105 / 100 * n / Real.log n := by
  obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp (hpnt (Ioo_mem_nhds
    (show (95 / 100 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 105 / 100 by norm_num)))
  refine ⟨max a 2, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have h := ha (n : ℝ) (le_trans (le_max_left _ _) hn)
  simp only [Set.mem_preimage, Set.mem_Ioo, Nat.floor_natCast] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨by exact_mod_cast hn2, ?_, ?_⟩
  · rw [div_le_iff₀ hlog]
    rw [lt_div_iff₀ hn0] at h1
    linarith
  · rw [le_div_iff₀ hlog]
    rw [div_lt_iff₀ hn0] at h2
    linarith

/-- The share of numbers escaping every prime wheel up to `n`. -/
noncomputable def mert (n : ℕ) : ℝ := ∏ p ∈ Nat.primesLE n, (1 - (p : ℝ)⁻¹)

/-- **Step.** From Mertens' third theorem: from some point on, the share escaping the wheels up to
`n` is within 5% of `e^(−γ) / log n`. -/
theorem mertens_eventually (hm : mertens_third_limit) :
    ∃ T : ℝ, ∀ n : ℕ, T ≤ n → 2 ≤ n ∧
      95 / 100 * Real.exp (-Real.eulerMascheroniConstant) / Real.log n ≤ mert n ∧
      mert n ≤ 105 / 100 * Real.exp (-Real.eulerMascheroniConstant) / Real.log n := by
  set G := Real.exp (-Real.eulerMascheroniConstant) with hG
  have hG0 : 0 < G := Real.exp_pos _
  obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp (hm (Ioo_mem_nhds
    (show 95 / 100 * G < G by linarith) (show G < 105 / 100 * G by linarith)))
  refine ⟨max a 2, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := le_trans (le_max_right _ _) hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have h := ha (n : ℝ) (le_trans (le_max_left _ _) hn)
  simp only [Set.mem_preimage, Set.mem_Ioo, Nat.floor_natCast] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨by exact_mod_cast hn2, ?_, ?_⟩
  · rw [div_le_iff₀ hlog]; unfold mert; linarith
  · rw [le_div_iff₀ hlog]; unfold mert; linarith

/-- **Routine.** The share escaping the wheels up to `N` is the share for the wheels up to `w`
times the product over the wheels above `w` up to `N`. -/
theorem mert_split {w N : ℕ} (h : w ≤ N) :
    mert N = mert w * ∏ p ∈ primes_in w N, (1 - 1 / (p : ℝ)) := by
  unfold mert
  have hU : Nat.primesLE N = Nat.primesLE w ∪ primes_in w N := by
    ext p
    unfold primes_in
    simp only [Finset.mem_union, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hpw : p ≤ w
      · exact Or.inl ⟨hpw, h2⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨le_trans h1 h, h2⟩
      · exact ⟨h2, h3⟩
  have hD : Disjoint (Nat.primesLE w) (primes_in w N) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Nat.mem_primesLE] at h1
    unfold primes_in at h2
    rw [Finset.mem_filter, Finset.mem_Ioc] at h2
    omega
  rw [hU, Finset.prod_union hD]
  congr 1
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [one_div]

/-- **Routine.** log s ≤ s/10 for s ≥ 60. -/
theorem log_le_tenth {s : ℝ} (hs : 60 ≤ s) : Real.log s ≤ s / 10 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s / 20 by linarith)
  rw [Real.log_div (show (0 : ℝ) < s by linarith).ne' (by norm_num)] at h1
  have e2 : (7 : ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith
  have e4 : (20 : ℝ) ≤ Real.exp 4 := by
    have e : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith
  have h20 : Real.log 20 ≤ 4 := by
    calc Real.log 20 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) e4
      _ = 4 := Real.log_exp 4
  linarith

/-- **Routine.** x^4/24 ≤ e^x for x ≥ 0. -/
theorem fourth_div_le_exp (x : ℝ) (hx : 0 ≤ x) : x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 4
  have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h24] at h
  exact h

/-! ### The exponent of the band count -/

/-- **Step.** With U = 10 L₂/L₃ and t = log(U/2), where L₂ = e^(L₃) and L₃ ≥ 60: t U / 2 ≥ 4.5 L₂. -/
theorem half_tU_ge {L2 L3 : ℝ} (hL3 : 60 ≤ L3) (hL2 : Real.log L2 = L3) (hL2pos : 0 < L2) :
    9 / 2 * L2 ≤ Real.log (10 * L2 / L3 / 2) * (10 * L2 / L3) / 2 := by
  have hL30 : 0 < L3 := by linarith
  have e1 : 10 * L2 / L3 / 2 = 5 * L2 / L3 := by ring
  have e2 : Real.log (5 * L2 / L3) = Real.log 5 + L3 - Real.log L3 := by
    rw [Real.log_div (mul_pos (by norm_num) hL2pos).ne' hL30.ne', Real.log_mul (by norm_num) hL2pos.ne', hL2]
  have hl5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlt := log_le_tenth hL3
  have ht : 9 / 10 * L3 ≤ Real.log (5 * L2 / L3) := by rw [e2]; linarith
  rw [e1]
  have e3 : Real.log (5 * L2 / L3) * (10 * L2 / L3) / 2
      = Real.log (5 * L2 / L3) * (5 * L2 / L3) := by ring
  rw [e3]
  have h5 : 0 ≤ 5 * L2 / L3 := div_nonneg (by linarith) hL30.le
  have h6 := mul_le_mul_of_nonneg_right ht h5
  have e4 : 9 / 10 * L3 * (5 * L2 / L3) = 9 / 2 * L2 := by field_simp; try ring
  linarith

/-! ### The bound -/

-- Long proof: many real quantities and floors are carried together.
set_option maxHeartbeats 4000000 in
/-- The claim `erdos_rankin_bound`. -/
theorem erdos_rankin_bound_step (hcov : erdos_rankin_cover) (hband : band_smooth_bound)
    (hpnt : prime_number_theorem) (hmer : mertens_third_limit) (hrec : prime_reciprocal_upper) :
    erdos_rankin_bound := by
  obtain ⟨T1, hT1⟩ := pnt_eventually hpnt
  obtain ⟨T2, hT2⟩ := mertens_eventually hmer
  obtain ⟨B, hB0, hB⟩ := hrec
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = max 60 (max (2 * B + 4) (max T1 T2 + 10)) := ⟨_, rfl⟩
  have hA60 : 60 ≤ A := by rw [hAdef]; exact le_max_left _ _
  have hAB : 2 * B + 4 ≤ A := by
    rw [hAdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hAT : max T1 T2 + 10 ≤ A := by
    rw [hAdef]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hT1A : T1 + 10 ≤ A := le_trans (by linarith [le_max_left T1 T2]) hAT
  have hT2A : T2 + 10 ≤ A := le_trans (by linarith [le_max_right T1 T2]) hAT
  refine ⟨1 / 4000, by norm_num, ⌈Real.exp (Real.exp (Real.exp A))⌉₊ + 8, fun x hx => ?_⟩
  -- the size of x and its logarithms
  have hxR : Real.exp (Real.exp (Real.exp A)) ≤ x := by
    have h1 := Nat.le_ceil (Real.exp (Real.exp (Real.exp A)))
    have h2 : ((⌈Real.exp (Real.exp (Real.exp A))⌉₊ + 8 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
    push_cast at h2
    linarith
  have hx8 : (8 : ℝ) ≤ x := by
    have h2 : ((⌈Real.exp (Real.exp (Real.exp A))⌉₊ + 8 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
    push_cast at h2
    have : (0 : ℝ) ≤ ⌈Real.exp (Real.exp (Real.exp A))⌉₊ := Nat.cast_nonneg _
    linarith
  have hx0 : (0 : ℝ) < x := by linarith
  obtain ⟨L1, hL1def⟩ : ∃ v : ℝ, v = Real.log x := ⟨_, rfl⟩
  obtain ⟨L2, hL2def⟩ : ∃ v : ℝ, v = Real.log L1 := ⟨_, rfl⟩
  obtain ⟨L3, hL3def⟩ : ∃ v : ℝ, v = Real.log L2 := ⟨_, rfl⟩
  have hL1 : Real.exp (Real.exp A) ≤ L1 := by
    rw [hL1def, ← Real.log_exp (Real.exp (Real.exp A))]
    exact Real.log_le_log (Real.exp_pos _) hxR
  have hL1pos : 0 < L1 := lt_of_lt_of_le (Real.exp_pos _) hL1
  have hL2 : Real.exp A ≤ L2 := by
    rw [hL2def, ← Real.log_exp (Real.exp A)]
    exact Real.log_le_log (Real.exp_pos _) hL1
  have hL2pos : 0 < L2 := lt_of_lt_of_le (Real.exp_pos _) hL2
  have hL3 : A ≤ L3 := by
    rw [hL3def, ← Real.log_exp A]
    exact Real.log_le_log (Real.exp_pos _) hL2
  have hL360 : 60 ≤ L3 := le_trans hA60 hL3
  have hL30 : 0 < L3 := by linarith
  have heL3 : Real.exp L3 = L2 := by rw [hL3def, Real.exp_log hL2pos]
  have heL2 : Real.exp L2 = L1 := by rw [hL2def, Real.exp_log hL1pos]
  have heL1 : Real.exp L1 = x := by rw [hL1def, Real.exp_log hx0]
  have hlogL2 : Real.log L2 = L3 := hL3def.symm
  have hlogL1 : Real.log L1 = L2 := hL2def.symm
  -- growth: L₂ ≥ L₃⁴/24 and L₁ ≥ L₂⁴/24
  have hg3 : L3 ^ 4 / 24 ≤ L2 := by rw [← heL3]; exact fourth_div_le_exp L3 hL30.le
  have hg2 : L2 ^ 4 / 24 ≤ L1 := by rw [← heL2]; exact fourth_div_le_exp L2 hL2pos.le
  have hg1 : L1 + 1 ≤ x := by rw [← heL1]; exact Real.add_one_le_exp L1
  have hL3sq : 3600 ≤ L3 ^ 2 := by nlinarith
  have hL3cube : 216000 ≤ L3 ^ 3 := by nlinarith
  have hL2big : 9000 * L3 ≤ L2 := by
    have h := mul_le_mul_of_nonneg_left hL3cube hL30.le
    have e : L3 * L3 ^ 3 = L3 ^ 4 := by ring
    nlinarith
  have hL2ge : 540000 ≤ L2 := by nlinarith
  have hL2one : 1 ≤ L2 := by linarith
  have hL2sq : (540000 : ℝ) * L2 ≤ L2 ^ 2 := by nlinarith
  have hL2cube : (540000 : ℝ) * L2 ^ 2 ≤ L2 ^ 3 := by nlinarith
  have hL1big : 22500 * L2 ^ 3 ≤ L1 := by
    have h := mul_le_mul_of_nonneg_left hL2ge (pow_nonneg hL2pos.le 3)
    have e : L2 ^ 3 * L2 = L2 ^ 4 := by ring
    nlinarith
  have hL1sq2 : 22500 * L2 ^ 2 ≤ L1 := by nlinarith
  have hL1L2 : 22500 * L2 ≤ L1 := by nlinarith
  have hL3L2 : L3 ≤ L2 := by linarith
  have hL2L1 : L2 ≤ L1 := by linarith
  have hL1x : L1 ≤ x := by linarith
  have hL3L2sq : L3 ≤ L2 ^ 2 := by nlinarith
  have hL1ne : L1 ≠ 0 := hL1pos.ne'
  have hL2ne : L2 ≠ 0 := hL2pos.ne'
  have hL3ne : L3 ≠ 0 := hL30.ne'
  have hAexp : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
  have hAL2 : A ≤ L2 := le_trans hAexp hL2
  have hBL2 : B + 2 ≤ L2 / 2 := by linarith
  -- U, t, z
  obtain ⟨U, hUdef⟩ : ∃ v : ℝ, v = 10 * L2 / L3 := ⟨_, rfl⟩
  have hU2 : 2 < U := by
    rw [hUdef, lt_div_iff₀ hL30]; linarith
  have hUle : U ≤ 10 * L2 := by
    rw [hUdef, div_le_iff₀ hL30]; nlinarith
  have hU0 : 0 < U := by linarith
  have hUne : U ≠ 0 := hU0.ne'
  have hLU : L1 / U = L1 * L3 / (10 * L2) := by
    rw [hUdef]; field_simp
    try ring
  have hLUbig : 20 * L2 + 2 ≤ L1 / U := by
    rw [hLU, le_div_iff₀ (by linarith)]
    have h1 : L1 ≤ L1 * L3 := by nlinarith
    nlinarith
  have hLUle : L1 / U ≤ L1 / 2 := div_le_div_of_nonneg_left hL1pos.le (by norm_num) hU2.le
  obtain ⟨t, htdef⟩ : ∃ v : ℝ, v = Real.log (U / 2) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; exact Real.log_pos (by linarith)
  have hetU : Real.exp t = U / 2 := by rw [htdef, Real.exp_log (by linarith)]
  have htU : t ≤ U := by
    rw [htdef]; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < U / 2 by linarith)]
  have htU2 : 9 / 2 * L2 ≤ t * U / 2 := by
    have h := half_tU_ge hL360 hlogL2 hL2pos
    rw [← hUdef, ← htdef] at h
    linarith
  obtain ⟨z, hzdef⟩ : ∃ v : ℝ, v = Real.exp (L1 / U) := ⟨_, rfl⟩
  have hlogz : Real.log z = L1 / U := by rw [hzdef, Real.log_exp]
  have hz2 : L1 ^ 20 + 2 ≤ z := by
    have h1 : Real.exp (20 * L2 + 2) ≤ z := by rw [hzdef]; exact Real.exp_le_exp.mpr hLUbig
    have h2 : Real.exp (20 * L2 + 2) = L1 ^ 20 * Real.exp 2 := by
      rw [Real.exp_add, ← heL2, ← Real.exp_nat_mul]; norm_num
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hL120 : 1 ≤ L1 ^ 20 := one_le_pow₀ (by linarith)
    nlinarith
  have hzx : z ≤ x / 4 := by
    have hlog4 : Real.log 4 ≤ L1 / 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have h1 : L1 / U ≤ L1 - Real.log 4 := by linarith
    have h2 : z ≤ Real.exp (L1 - Real.log 4) := by rw [hzdef]; exact Real.exp_le_exp.mpr h1
    rw [Real.exp_sub, heL1, Real.exp_log (by norm_num)] at h2
    exact h2
  -- the sizes as whole numbers
  obtain ⟨w, hwdef⟩ : ∃ n : ℕ, n = ⌊L1 ^ 20⌋₊ := ⟨_, rfl⟩
  obtain ⟨zN, hzNdef⟩ : ∃ n : ℕ, n = ⌊z⌋₊ := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ v : ℝ, v = L1 * L3 / (1000 * L2 ^ 2) := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ n : ℕ, n = ⌊R * x⌋₊ := ⟨_, rfl⟩
  have hL120 : L1 ≤ L1 ^ 20 := by
    have h1 : (1 : ℝ) ≤ L1 := by linarith
    calc L1 = L1 ^ 1 := (pow_one L1).symm
      _ ≤ L1 ^ 20 := pow_le_pow_right₀ h1 (by norm_num)
  have hw1 : L1 ^ 20 - 1 ≤ (w : ℝ) := by
    rw [hwdef]; linarith [Nat.lt_floor_add_one (L1 ^ 20)]
  have hw2 : (w : ℝ) ≤ L1 ^ 20 := by rw [hwdef]; exact Nat.floor_le (by positivity)
  have hzN1 : z - 1 ≤ (zN : ℝ) := by rw [hzNdef]; linarith [Nat.lt_floor_add_one z]
  have hzpos : 0 < z := by rw [hzdef]; exact Real.exp_pos _
  have hzN2 : (zN : ℝ) ≤ z := by rw [hzNdef]; exact Nat.floor_le hzpos.le
  have hR3 : 3 ≤ R := by
    rw [hRdef, le_div_iff₀ (mul_pos (by norm_num) (pow_pos hL2pos 2))]
    have h1 : L1 ≤ L1 * L3 := by nlinarith
    nlinarith
  have hy1 : R * x - 1 ≤ (y : ℝ) := by rw [hydef]; linarith [Nat.lt_floor_add_one (R * x)]
  have hy2 : (y : ℝ) ≤ R * x := by rw [hydef]; exact Nat.floor_le (mul_nonneg (by linarith) hx0.le)
  have hwz : w < zN := by
    have : (w : ℝ) < zN := by linarith
    exact_mod_cast this
  have hzx4 : 4 * zN ≤ x := by
    have : (4 * zN : ℝ) ≤ x := by linarith
    exact_mod_cast this
  have h2xy : 2 * (x : ℝ) ≤ y := by nlinarith [mul_le_mul_of_nonneg_right hR3 hx0.le]
  have hxy : x ≤ y := by
    have : (x : ℝ) ≤ y := by linarith
    exact_mod_cast this
  have h4y : 4 * y < (x + 1) * (w + 1) := by
    have h4R : 4 * R ≤ L1 := by
      rw [hRdef]
      rw [show 4 * (L1 * L3 / (1000 * L2 ^ 2)) = L1 * (4 * L3 / (1000 * L2 ^ 2)) by ring]
      have : 4 * L3 / (1000 * L2 ^ 2) ≤ 1 := by
        rw [div_le_one (mul_pos (by norm_num) (pow_pos hL2pos 2))]; nlinarith
      nlinarith
    have : (4 * y : ℝ) < ((x : ℝ) + 1) * ((w : ℝ) + 1) := by
      have h1 : (4 * y : ℝ) ≤ x * L1 := by nlinarith [mul_le_mul_of_nonneg_right h4R hx0.le]
      have hLw : L1 ≤ (w : ℝ) + 1 := by linarith
      have h2 : (x : ℝ) * L1 < (x + 1) * (w + 1) := by nlinarith [mul_le_mul_of_nonneg_left hLw hx0.le]
      linarith
    exact_mod_cast this
  -- logarithms of the sizes
  have hlogx : Real.log x = L1 := hL1def.symm
  have hyR : (x : ℝ) ≤ y := by exact_mod_cast hxy
  have hlogy : L1 ≤ Real.log y := by rw [← hlogx]; exact Real.log_le_log hx0 hyR
  have hwpos : (1 : ℝ) ≤ w := by linarith
  have hlogw : Real.log w ≤ 20 * L2 := by
    have h := Real.log_le_log (by linarith) hw2
    rw [Real.log_pow, hlogL1] at h
    push_cast at h
    linarith
  have hlogw0 : 0 < Real.log w := Real.log_pos (by linarith)
  have hzN2' : z / 2 ≤ (zN : ℝ) := by linarith
  have hlogzN : 9 / 10 * (L1 / U) ≤ Real.log zN := by
    have h := Real.log_le_log (by linarith) hzN2'
    rw [Real.log_div hzpos.ne' (by norm_num), hlogz] at h
    have hl2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
    linarith
  -- thresholds
  have hwT1 : T1 ≤ (w : ℝ) := by linarith
  have hwT2 : T2 ≤ (w : ℝ) := by linarith
  have hzNw : (w : ℝ) ≤ zN := by exact_mod_cast hwz.le
  have hxw : (zN : ℝ) ≤ x := by linarith
  -- the primes of the stretch: Q ≤ 1.05 y / L1
  have hQ : ((primes_in x y).card : ℝ) ≤ 105 / 100 * y / L1 := by
    rw [primes_in_card hxy]
    obtain ⟨_, _, hπy⟩ := hT1 y (by linarith)
    have hπx : (0 : ℝ) ≤ Nat.primeCounting x := Nat.cast_nonneg _
    have h1 : 105 / 100 * (y : ℝ) / Real.log y ≤ 105 / 100 * y / L1 :=
      div_le_div_of_nonneg_left (by positivity) hL1pos hlogy
    linarith
  -- the primes above a quarter of x: P ≥ 0.65 x / L1
  have hP : 65 / 100 * x / L1 ≤ ((primes_in (x / 4) x).card : ℝ) := by
    rw [primes_in_card (Nat.div_le_self x 4)]
    have hdm := Nat.div_add_mod x 4
    have hml := Nat.mod_lt x (show 4 > 0 by norm_num)
    have hdmR : 4 * ((x / 4 : ℕ) : ℝ) + ((x % 4 : ℕ) : ℝ) = x := by exact_mod_cast hdm
    have hmlR : ((x % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast hml
    have hm0 : (0 : ℝ) ≤ ((x % 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hx4a : ((x / 4 : ℕ) : ℝ) ≤ x / 4 := by linarith
    have hx4b : (x : ℝ) / 8 ≤ ((x / 4 : ℕ) : ℝ) := by linarith
    obtain ⟨_, hπx, _⟩ := hT1 x (by linarith)
    obtain ⟨_, _, hπ4⟩ := hT1 (x / 4) (by linarith)
    rw [hlogx] at hπx
    have hlog4 : 9 / 10 * L1 ≤ Real.log ((x / 4 : ℕ) : ℝ) := by
      have h := Real.log_le_log (by linarith) hx4b
      rw [Real.log_div hx0.ne' (by norm_num), hlogx] at h
      have hl8 : Real.log 8 ≤ 7 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num); linarith
      linarith
    have hlog4pos : 0 < Real.log ((x / 4 : ℕ) : ℝ) := by linarith
    have h1 : 105 / 100 * ((x / 4 : ℕ) : ℝ) / Real.log ((x / 4 : ℕ) : ℝ)
        ≤ 105 / 100 * (x / 4) / (9 / 10 * L1) := by
      apply div_le_div₀ (by positivity) (by linarith) (by linarith) hlog4
    have e : 105 / 100 * ((x : ℝ) / 4) / (9 / 10 * L1) = 7 / 24 * x / L1 := by
      field_simp; try ring
    have h2 : 95 / 100 * (x : ℝ) / L1 - 7 / 24 * x / L1 = (95 / 100 - 7 / 24) * (x / L1) := by ring
    have h3 : 65 / 100 * (x : ℝ) / L1 = 65 / 100 * (x / L1) := by ring
    have h4 : 0 ≤ (x : ℝ) / L1 := div_nonneg (Nat.cast_nonneg _) hL1pos.le
    nlinarith
  -- the product over the middle wheels ≤ 246 L2² / (L1 L3)
  have hprod : ∏ p ∈ primes_in w zN, (1 - 1 / (p : ℝ)) ≤ 246 * L2 ^ 2 / (L1 * L3) := by
    obtain ⟨_, hmw, _⟩ := hT2 w hwT2
    obtain ⟨_, _, hmz⟩ := hT2 zN (by linarith)
    set G := Real.exp (-Real.eulerMascheroniConstant) with hG
    have hG0 : 0 < G := Real.exp_pos _
    have hsplit := mert_split hwz.le
    have hmw0 : 0 < mert w := lt_of_lt_of_le (div_pos (mul_pos (by norm_num) hG0) hlogw0) hmw
    have hlogzN0 : 0 < Real.log zN := by
      have : 0 < L1 / U := div_pos hL1pos hU0
      linarith
    have hq : ∏ p ∈ primes_in w zN, (1 - 1 / (p : ℝ)) = mert zN / mert w := by
      rw [hsplit, mul_div_cancel_left₀ _ hmw0.ne']
    rw [hq, div_le_iff₀ hmw0]
    -- mert zN ≤ 1.05 G / log zN and mert w ≥ 0.95 G / log w
    have h1 : mert zN ≤ 105 / 100 * G / (9 / 10 * (L1 / U)) :=
      le_trans hmz (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hG0.le)
        (mul_pos (by norm_num) (div_pos hL1pos hU0)) hlogzN)
    have h2 : 95 / 100 * G / (20 * L2) ≤ mert w :=
      le_trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hG0.le) hlogw0 hlogw) hmw
    have hK0 : 0 ≤ 246 * L2 ^ 2 / (L1 * L3) := div_nonneg (by positivity) (mul_pos hL1pos hL30).le
    have h3 : 246 * L2 ^ 2 / (L1 * L3) * (95 / 100 * G / (20 * L2))
        ≤ 246 * L2 ^ 2 / (L1 * L3) * mert w :=
      mul_le_mul_of_nonneg_left h2 hK0
    have hGL : 0 ≤ G * L2 / (L1 * L3) := div_nonneg (mul_nonneg hG0.le hL2pos.le) (mul_pos hL1pos hL30).le
    have eL : 105 / 100 * G / (9 / 10 * (L1 / U)) = 35 / 3 * (G * L2 / (L1 * L3)) := by
      rw [hUdef]; field_simp; try ring
    have eR : 246 * L2 ^ 2 / (L1 * L3) * (95 / 100 * G / (20 * L2)) = 2337 / 200 * (G * L2 / (L1 * L3)) := by
      field_simp; try ring
    have h4 : 105 / 100 * G / (9 / 10 * (L1 / U)) ≤ 246 * L2 ^ 2 / (L1 * L3) * (95 / 100 * G / (20 * L2)) := by
      rw [eL, eR]; nlinarith
    linarith
  -- the leftover primes: Q · prod ≤ 0.26 x / L1
  have hQP : ((primes_in x y).card : ℝ) * ∏ p ∈ primes_in w zN, (1 - 1 / (p : ℝ))
      ≤ 26 / 100 * x / L1 := by
    have hprod0 : 0 ≤ ∏ p ∈ primes_in w zN, (1 - 1 / (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp1 : (1 : ℝ) ≤ p := by
        have := (mem_primes_in.mp hp).2.2.one_lt
        exact_mod_cast this.le
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1
      linarith
    have h1 := mul_le_mul hQ hprod hprod0 (div_nonneg (by positivity) hL1pos.le)
    have h2 : 105 / 100 * (y : ℝ) / L1 * (246 * L2 ^ 2 / (L1 * L3))
        ≤ 105 / 100 * (R * x) / L1 * (246 * L2 ^ 2 / (L1 * L3)) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (by positivity) (mul_pos hL1pos hL30).le)
      apply div_le_div_of_nonneg_right _ hL1pos.le
      linarith
    have e : 105 / 100 * (R * x) / L1 * (246 * L2 ^ 2 / (L1 * L3)) = 25830 / 100000 * x / L1 := by
      rw [hRdef]; field_simp; try ring
    have h3 : 25830 / 100000 * (x : ℝ) / L1 ≤ 26 / 100 * x / L1 :=
      div_le_div_of_nonneg_right (by linarith) hL1pos.le
    linarith
  -- the numbers built from the middle wheels: at most y / L1³ ≤ 0.01 x / L1
  have hsm : ((mid_smooth w zN x y).card : ℝ) ≤ 1 / 100 * x / L1 := by
    have hsub : mid_smooth w zN x y ⊆ smooth_upto (primes_in w zN) y := by
      intro n hn
      unfold mid_smooth at hn
      rw [Finset.mem_filter, Finset.mem_Ioc] at hn
      unfold smooth_upto
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, hn.1.2⟩, fun p hp => ?_⟩
      exact mem_primes_in.mpr ⟨(hn.2 p hp).1, (hn.2 p hp).2, Nat.prime_of_mem_primeFactors hp⟩
    have hcard := Finset.card_le_card hsub
    have hW : ∀ p ∈ primes_in w zN, p.Prime ∧ (p : ℝ) ≤ z ∧ 2 * Real.exp t ≤ p := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_primes_in.mp hp
      refine ⟨h3, ?_, ?_⟩
      · have : (p : ℝ) ≤ zN := by exact_mod_cast h2
        linarith
      · rw [hetU]
        have : (w : ℝ) < p := by exact_mod_cast h1
        have : U ≤ (w : ℝ) := by linarith
        linarith
    have hz1 : 1 ≤ z := by linarith [pow_nonneg hL1pos.le 20]
    have h2t : 2 * t ≤ Real.log z := by rw [hlogz]; linarith
    have hb := hband (primes_in w zN) y z t hz1 ht0 h2t hW
    -- the sums over the middle wheels
    have hS1 : ∑ p ∈ primes_in w zN, 1 / (p : ℝ) ≤ L2 + B := by
      have hz2' : (2 : ℝ) ≤ z := by linarith [pow_nonneg hL1pos.le 20]
      have h1 := hB z hz2'
      have h2 : ∑ p ∈ primes_in w zN, 1 / (p : ℝ)
          ≤ ∑ p ∈ Finset.Ioc 0 ⌊z⌋₊ with p.Prime, (1 : ℝ) / p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨h1, h2, h3⟩ := mem_primes_in.mp hp
          rw [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨h3.pos, by rw [← hzNdef]; exact h2⟩, h3⟩
        · intro p _ _; positivity
      have h3 : Real.log (Real.log z) ≤ L2 := by
        rw [hlogz, ← hlogL1]
        exact Real.log_le_log (div_pos hL1pos hU0) (div_le_self hL1pos.le (show 1 ≤ U by linarith))
      linarith
    have hS2 : ∑ p ∈ primes_in w zN, 1 / (p : ℝ) ^ 2 ≤ (L2 + B) / w := by
      have h1 : ∑ p ∈ primes_in w zN, 1 / (p : ℝ) ^ 2
          ≤ ∑ p ∈ primes_in w zN, (1 / (w : ℝ)) * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hwp : (w : ℝ) < p := by exact_mod_cast (mem_primes_in.mp hp).1
        have hp0 : (0 : ℝ) < p := by linarith
        rw [div_mul_div_comm, one_mul, sq]
        exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) hp0)
          (mul_le_mul_of_nonneg_right hwp.le hp0.le)
      rw [← Finset.mul_sum] at h1
      have h2 : 1 / (w : ℝ) * ∑ p ∈ primes_in w zN, 1 / (p : ℝ) ≤ 1 / (w : ℝ) * (L2 + B) :=
        mul_le_mul_of_nonneg_left hS1 (by positivity)
      have e : 1 / (w : ℝ) * (L2 + B) = (L2 + B) / w := by ring
      linarith
    -- the exponent is at most −3 L2
    have hE : -(t / Real.log z) * Real.log y + ∑ p ∈ primes_in w zN, 1 / (p : ℝ)
        + t * Real.exp t * (1 + (Real.log 4 + 4) / Real.log z)
        + Real.exp (2 * t) * ∑ p ∈ primes_in w zN, 1 / (p : ℝ) ^ 2 ≤ -(3 * L2) := by
      have hlz : 0 < Real.log z := by rw [hlogz]; exact div_pos hL1pos hU0
      -- first term ≤ −t U
      have e1 : t / Real.log z * L1 = t * U := by
        rw [hlogz]; field_simp
        try ring
      have h1 : t * U ≤ t / Real.log z * Real.log y := by
        rw [← e1]; exact mul_le_mul_of_nonneg_left hlogy (div_nonneg ht0.le hlz.le)
      -- third term ≤ t U / 2 + 1
      have hC : Real.log 4 + 4 ≤ 7 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
      have h3 : t * Real.exp t * (1 + (Real.log 4 + 4) / Real.log z) ≤ t * U / 2 + 1 := by
        rw [hetU, hlogz]
        have hC0 : 0 ≤ Real.log 4 + 4 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
        have e3 : t * (U / 2) * (1 + (Real.log 4 + 4) / (L1 / U))
            = t * U / 2 + t * U ^ 2 * (Real.log 4 + 4) / (2 * L1) := by field_simp; try ring
        rw [e3]
        have h31 : t * U ^ 2 * (Real.log 4 + 4) ≤ U * U ^ 2 * 7 := by
          have h := mul_le_mul_of_nonneg_right htU (pow_nonneg hU0.le 2)
          exact mul_le_mul h hC hC0 (mul_nonneg hU0.le (pow_nonneg hU0.le 2))
        have h32 : U * U ^ 2 * 7 ≤ 2 * L1 := by
          have : U ^ 3 ≤ (10 * L2) ^ 3 := pow_le_pow_left₀ hU0.le hUle 3
          have e : U * U ^ 2 = U ^ 3 := by ring
          nlinarith
        have : t * U ^ 2 * (Real.log 4 + 4) / (2 * L1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith
      -- fourth term ≤ 1
      have h4 : Real.exp (2 * t) * ∑ p ∈ primes_in w zN, 1 / (p : ℝ) ^ 2 ≤ 1 := by
        have e2t : Real.exp (2 * t) = (U / 2) ^ 2 := by
          rw [show 2 * t = t + t by ring, Real.exp_add, hetU]; ring
        rw [e2t]
        have h41 : (U / 2) ^ 2 * ∑ p ∈ primes_in w zN, 1 / (p : ℝ) ^ 2 ≤ (U / 2) ^ 2 * ((L2 + B) / w) :=
          mul_le_mul_of_nonneg_left hS2 (by positivity)
        have h42 : (U / 2) ^ 2 * ((L2 + B) / w) ≤ 1 := by
          rw [show (U / 2) ^ 2 * ((L2 + B) / w) = U ^ 2 * (L2 + B) / (4 * w) by ring]
          rw [div_le_one (by linarith)]
          have hU2' : U ^ 2 ≤ (10 * L2) ^ 2 := pow_le_pow_left₀ hU0.le hUle 2
          have hLB : L2 + B ≤ 2 * L2 := by linarith
          have h1' : U ^ 2 * (L2 + B) ≤ (10 * L2) ^ 2 * (2 * L2) :=
            mul_le_mul hU2' hLB (by linarith) (by positivity)
          nlinarith
        linarith
      linarith
    have hexp : Real.exp (-(3 * L2)) = 1 / L1 ^ 3 := by
      rw [Real.exp_neg, show 3 * L2 = (3 : ℕ) * L2 by norm_num, Real.exp_nat_mul, heL2, one_div]
    have hb2 : ((smooth_upto (primes_in w zN) y).card : ℝ) ≤ y * (1 / L1 ^ 3) := by
      rw [← hexp]
      exact le_trans hb (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (Nat.cast_nonneg _))
    have hcardR : ((mid_smooth w zN x y).card : ℝ) ≤ (smooth_upto (primes_in w zN) y).card := by
      exact_mod_cast hcard
    have h5 : (y : ℝ) * (1 / L1 ^ 3) ≤ R * x * (1 / L1 ^ 3) :=
      mul_le_mul_of_nonneg_right hy2 (div_nonneg zero_le_one (pow_pos hL1pos 3).le)
    have e5 : R * x * (1 / L1 ^ 3) = (L3 / (1000 * L2 ^ 2 * L1)) * (x / L1) := by
      rw [hRdef]; field_simp; try ring
    have h6 : L3 / (1000 * L2 ^ 2 * L1) ≤ 1 / 100 := by
      rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) (pow_pos hL2pos 2)) hL1pos)]
      have h1 : L2 ^ 2 ≤ L2 ^ 2 * L1 := by nlinarith
      nlinarith
    have h7 : (L3 / (1000 * L2 ^ 2 * L1)) * (x / L1) ≤ 1 / 100 * (x / L1) :=
      mul_le_mul_of_nonneg_right h6 (div_nonneg (Nat.cast_nonneg _) hL1pos.le)
    have e7 : 1 / 100 * ((x : ℝ) / L1) = 1 / 100 * x / L1 := by ring
    linarith
  -- the counts fit
  have hfit : ((primes_in x y).card : ℝ) * ∏ p ∈ primes_in w zN, (1 - 1 / (p : ℝ))
      + (mid_smooth w zN x y).card ≤ (primes_in (x / 4) x).card := by
    have h : 26 / 100 * (x : ℝ) / L1 + 1 / 100 * x / L1 ≤ 65 / 100 * x / L1 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hL1pos.le
    linarith
  obtain ⟨b, hb⟩ := hcov w zN x y hwz hzx4 h4y hfit
  refine ⟨y - x, ?_, b, x + 1, hb⟩
  -- the length
  have hcast : ((y - x : ℕ) : ℝ) = y - x := by rw [Nat.cast_sub hxy]
  rw [hcast, hlogx, hlogL1, hlogL2]
  have e : 1 / 4000 * (x : ℝ) * L1 * L3 / L2 ^ 2 = R * x / 4 := by rw [hRdef]; field_simp; try ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hR3 hx0.le]

end RNS.ErdosRankinBound

#print axioms RNS.ErdosRankinBound.erdos_rankin_bound_step
