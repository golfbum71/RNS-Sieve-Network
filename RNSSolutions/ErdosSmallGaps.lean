/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.ErdosSmallGaps.Conclusions
import RNSNetwork.Nodes.PrimeNumberTheorem.Conclusions
import RNSNetwork.Nodes.SelbergTwinRails.Conclusions
import RNSNetwork.Nodes.Schnirelmann.Conclusions
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds          -- `Real.log_two_lt_d9`
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-!
# Proofs for ErdosSmallGaps

Built clean by `lake build RNSSolutions` on 2026-12-26; `#print axioms` shows only
the standard three.

Imports claims only, never other nodes' proofs. The step takes the prime
number theorem, Selberg's pair bound at every gap and the second moment of the
pair factor as named hypotheses; the arrows are joined in
`RNSSolutions/Assemble.lean`.

The argument, with `L` the logarithm of `2X`, `c` small and `X` large. Suppose
from some point on every prime `p` has no prime in `(p, p + (1 − c) log p)`.
Take the primes `P` between `X` and `2X`. Split them into those whose next
prime is at most `g₁ = (1 + c) L` away (the set `S`) and the rest. Going up
through `P`, each prime is at least `g₀ = (1 − c) log X` below the next, and
at least `g₁` below it if it is not in `S`, so `g₀ |S| + g₁ (|P| − |S|)` is at
most `X + g₁` (`separated_sum`). Each prime of `S` starts a prime pair at a
gap between `g₀` and `g₁`, so `|S|` is at most Selberg's bound summed over that
band of gaps; the band has about `2 c L` gaps and the pair factor's second
moment keeps its sum at about `(C + 3) t L` with `c = t²` (`band_sum_le`). The
prime number theorem gives `|P| L ≥ (1 − c/4) X` (`pnt_window`). Then
`(1 + c/2) X ≤ X + 2L + 0.08 c X`, which fails once `L ≤ c X / 32`.
-/

namespace RNS.ErdosSmallGaps

open Filter Topology RNS.PrimeNumberTheorem RNS.SelbergTwinRails RNS.Schnirelmann

/-! ### Separated points -/

/-- **Step.** Points going up, each at least its own spacing below the next: the spacings, added,
are at most the distance from a lower bound to the top point plus the top point's spacing. -/
theorem separated_sum_aux (s : ℕ → ℝ) (P : Finset ℕ) :
    (∀ p ∈ P, ∀ q ∈ P, p < q → (p : ℝ) + s p ≤ q) → ∀ a : ℕ, (∀ p ∈ P, a ≤ p) →
    ∀ m ∈ P, (∀ p ∈ P, p ≤ m) → ∑ p ∈ P, s p ≤ ((m : ℝ) - a) + s m := by
  induction P using Finset.induction_on_max with
  | empty =>
    intro _ a _ m hm
    exact absurd hm (Finset.notMem_empty m)
  | insert x t hlt ih =>
    intro hsep a ha m hm hmax
    have hxt : x ∉ t := fun h => lt_irrefl x (hlt x h)
    -- the top point is the new one
    have hmx : m = x := by
      rcases Finset.mem_insert.mp hm with h | h
      · exact h
      · exact absurd (hmax x (Finset.mem_insert_self x t)) (not_le.mpr (hlt m h))
    rw [hmx, Finset.sum_insert hxt]
    have hax : (a : ℝ) ≤ x := by exact_mod_cast ha x (Finset.mem_insert_self x t)
    rcases t.eq_empty_or_nonempty with ht | ht
    · rw [ht, Finset.sum_empty]
      linarith
    · -- the top point of the rest is at least its spacing below x
      obtain ⟨m', hm', hm'max⟩ := Finset.exists_max_image t id ht
      have ih' := ih (fun p hp q hq hpq => hsep p (Finset.mem_insert_of_mem hp) q
          (Finset.mem_insert_of_mem hq) hpq) a (fun p hp => ha p (Finset.mem_insert_of_mem hp))
        m' hm' hm'max
      have hsep' := hsep m' (Finset.mem_insert_of_mem hm') x (Finset.mem_insert_self x t)
        (hlt m' hm')
      linarith

/-! ### The pair factor over a band -/

/-- **Routine.** x ≤ (t/2) x² + 1/(2t) for t > 0. -/
theorem le_half_sq_add (t x : ℝ) (ht : 0 < t) : x ≤ t / 2 * x ^ 2 + 1 / (2 * t) := by
  have h2t : 0 < 2 * t := by linarith
  have h1 : 0 ≤ (t * x - 1) ^ 2 / (2 * t) := div_nonneg (sq_nonneg _) h2t.le
  have h2 : (t * x - 1) ^ 2 / (2 * t) = t / 2 * x ^ 2 + 1 / (2 * t) - x := by
    field_simp
    try ring
  linarith

/-- **Step.** On any set H of gaps from 1 to Y, the pair factor adds up to at most
(t/2) C Y + |H|/(2t), where C bounds its second moment. -/
theorem band_sum_le {C : ℝ} (hC : ∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, pair_factor n ^ 2 ≤ C * N)
    (t : ℝ) (ht : 0 < t) (H : Finset ℕ) (Y : ℕ) (hH : H ⊆ Finset.Ioc 0 Y) :
    ∑ h ∈ H, pair_factor h ≤ t / 2 * (C * Y) + H.card / (2 * t) := by
  have h1 : ∑ h ∈ H, pair_factor h ≤ ∑ h ∈ H, (t / 2 * pair_factor h ^ 2 + 1 / (2 * t)) :=
    Finset.sum_le_sum (fun h _ => le_half_sq_add t (pair_factor h) ht)
  have h2 : ∑ h ∈ H, pair_factor h ^ 2 ≤ ∑ n ∈ Finset.Ioc 0 Y, pair_factor n ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hH (fun n _ _ => sq_nonneg _)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
  have h3 : t / 2 * ∑ h ∈ H, pair_factor h ^ 2 ≤ t / 2 * (C * Y) :=
    mul_le_mul_of_nonneg_left (h2.trans (hC Y)) (div_nonneg ht.le (by norm_num))
  have h4 : (H.card : ℝ) * (1 / (2 * t)) = H.card / (2 * t) := by ring
  linarith

/-! ### Primes between X and 2X -/

/-- **Routine.** The primes between X (excluded) and 2X are π(2X) − π(X) in number. -/
theorem window_card (X : ℕ) :
    (((Finset.Ioc X (2 * X)).filter Nat.Prime).card : ℝ)
      = (Nat.primeCounting (2 * X) : ℝ) - Nat.primeCounting X := by
  have hsub : Nat.primesLE X ⊆ Nat.primesLE (2 * X) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have heq : Nat.primesLE (2 * X) \ Nat.primesLE X = (Finset.Ioc X (2 * X)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by by_contra hc; exact h3 ⟨by omega, h2⟩, h1⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h3⟩, fun h => absurd h.1 (by omega)⟩
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [heq, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h
  have h' : (((Finset.Ioc X (2 * X)).filter Nat.Prime).card : ℝ) + Nat.primeCounting X
      = Nat.primeCounting (2 * X) := by exact_mod_cast h
  linarith

/-- **Step.** From the prime number theorem: for any δ in (0, 1], from some point on the primes
between X and 2X number at least (1 − 5δ) X / log 2X. -/
theorem pnt_window (hpnt : prime_number_theorem) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      (1 - 5 * δ) * X / Real.log ((2 * X : ℕ) : ℝ)
        ≤ (((Finset.Ioc X (2 * X)).filter Nat.Prime).card : ℝ) := by
  obtain ⟨x0, hx0⟩ := Filter.mem_atTop_sets.mp (hpnt (Ioo_mem_nhds (show 1 - δ < 1 by linarith)
    (show (1 : ℝ) < 1 + δ by linarith)))
  refine ⟨⌈max x0 (Real.exp (1 / δ))⌉₊ + 1, fun X hX => ?_⟩
  have hXc : max x0 (Real.exp (1 / δ)) ≤ (X : ℝ) := by
    have h1 : max x0 (Real.exp (1 / δ)) ≤ (⌈max x0 (Real.exp (1 / δ))⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈max x0 (Real.exp (1 / δ))⌉₊ + 1 : ℕ) : ℝ) ≤ X := by exact_mod_cast hX
    push_cast at h2
    linarith
  have hx0X : x0 ≤ (X : ℝ) := le_trans (le_max_left _ _) hXc
  have hexpX : Real.exp (1 / δ) ≤ (X : ℝ) := le_trans (le_max_right _ _) hXc
  have hX1 : (1 : ℝ) < X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (one_div_pos.mpr hδ)) hexpX
  have hX0 : (0 : ℝ) < X := by linarith
  have h2X : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
  have hx02X : x0 ≤ ((2 * X : ℕ) : ℝ) := by rw [h2X]; linarith
  -- the logarithms
  have hlX : 1 / δ ≤ Real.log X := by
    rw [← Real.log_exp (1 / δ)]; exact Real.log_le_log (Real.exp_pos _) hexpX
  have hlX0 : 0 < Real.log X := lt_of_lt_of_le (one_div_pos.mpr hδ) hlX
  have hL : Real.log ((2 * X : ℕ) : ℝ) = Real.log 2 + Real.log X := by
    rw [h2X, Real.log_mul (by norm_num) hX0.ne']
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hlog20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- log 2 ≤ δ log X, so log 2X ≤ (1 + δ) log X
  have hδl : 1 ≤ δ * Real.log X := by
    have := mul_le_mul_of_nonneg_left hlX hδ.le
    rwa [mul_one_div_cancel hδ.ne'] at this
  have hLle : Real.log ((2 * X : ℕ) : ℝ) ≤ (1 + δ) * Real.log X := by rw [hL]; linarith
  have hLpos : 0 < Real.log ((2 * X : ℕ) : ℝ) := by rw [hL]; linarith
  -- the prime number theorem at X and at 2X
  have hA0 := hx0 (X : ℝ) hx0X
  have hB0 := hx0 ((2 * X : ℕ) : ℝ) hx02X
  simp only [Set.mem_preimage, Set.mem_Ioo, Nat.floor_natCast] at hA0 hB0
  have hA := hA0.2
  have hB := hB0.1
  have hA' : (Nat.primeCounting X : ℝ) * Real.log X < (1 + δ) * X := by
    rwa [div_lt_iff₀ hX0] at hA
  have hB' : (1 - δ) * (2 * X) < (Nat.primeCounting (2 * X) : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
    rw [lt_div_iff₀ (by rw [h2X]; linarith)] at hB
    have e : (1 - δ) * ((2 * X : ℕ) : ℝ) = (1 - δ) * (2 * X) := by rw [h2X]
    linarith
  -- π(X) L ≤ π(X)(1 + δ) log X < (1 + δ)² X
  have hπ0 : (0 : ℝ) ≤ Nat.primeCounting X := Nat.cast_nonneg _
  have hC1 : (Nat.primeCounting X : ℝ) * Real.log ((2 * X : ℕ) : ℝ)
      ≤ (Nat.primeCounting X : ℝ) * ((1 + δ) * Real.log X) :=
    mul_le_mul_of_nonneg_left hLle hπ0
  have hC2 : (1 + δ) * ((Nat.primeCounting X : ℝ) * Real.log X) ≤ (1 + δ) * ((1 + δ) * X) :=
    mul_le_mul_of_nonneg_left hA'.le (by linarith)
  have hδsq : δ * δ * X ≤ δ * X := by
    have := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hδ.le hX0.le)
    nlinarith
  rw [window_card, div_le_iff₀ hLpos]
  nlinarith [hB', hC1, hC2, hδsq]

/-! ### The count -/

/-- The prime p has another prime above it within g. -/
def near_next (g : ℝ) (p : ℕ) : Prop := ∃ r : ℕ, r.Prime ∧ p < r ∧ (r : ℝ) ≤ p + g

-- Long proof: many real quantities are carried together; the default heartbeat limit runs out.
set_option maxHeartbeats 2000000 in
/-- **Key.** If, past M, no prime p has another prime closer than (1 − c) log p, then a contradiction
follows at a suitable X. Here c = t², with t = 1/(4000000 (C + 3)). -/
theorem no_small_gaps_false (hsel : selberg_gap_bound) {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ N : ℕ, ∑ n ∈ Finset.Ioc 0 N, pair_factor n ^ 2 ≤ C * N)
    (t c : ℝ) (htdef : t = 1 / (4000000 * (C + 3))) (hcdef : c = t ^ 2) (M X : ℕ)
    (hgap : ∀ p : ℕ, M ≤ p → p.Prime → ∀ r : ℕ, r.Prime → p < r →
      (1 - c) * Real.log p ≤ (r : ℝ) - p)
    (hMX : M ≤ X) (hX8 : (5184 : ℝ) ^ 8 ≤ ((2 * X : ℕ) : ℝ))
    (hXexp : Real.exp (2 / c) ≤ (X : ℝ))
    (hLsmall : Real.log ((2 * X : ℕ) : ℝ) ≤ c * X / 32)
    (hPNT : (1 - 5 * (c / 20)) * X / Real.log ((2 * X : ℕ) : ℝ)
        ≤ (((Finset.Ioc X (2 * X)).filter Nat.Prime).card : ℝ)) : False := by
  classical
  -- sizes of t and c
  have hC3 : C + 3 ≠ 0 := by linarith
  have ht0 : 0 < t := by rw [htdef]; apply div_pos one_pos; linarith
  have htC : (C + 3) * t = 1 / 4000000 := by
    rw [htdef]; field_simp
    try ring
  have h3t : 3 * t ≤ (C + 3) * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have ht1 : t ≤ 1 / 12000000 := by linarith
  have hc0 : 0 < c := by rw [hcdef]; exact pow_pos ht0 2
  have hc1 : c ≤ 1 := by rw [hcdef]; nlinarith
  have hct : c < 1 := by rw [hcdef]; nlinarith
  -- X and the logarithms
  have hX1 : (1 : ℝ) < X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (div_pos two_pos hc0)) hXexp
  have hX0 : (0 : ℝ) < X := by linarith
  have h2X : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
  set L := Real.log ((2 * X : ℕ) : ℝ) with hLdef
  set lX := Real.log (X : ℝ) with hlXdef
  have hlX : 2 / c ≤ lX := by
    rw [hlXdef, ← Real.log_exp (2 / c)]; exact Real.log_le_log (Real.exp_pos _) hXexp
  have hlX0 : 0 < lX := lt_of_lt_of_le (div_pos two_pos hc0) hlX
  have hLsplit : L = Real.log 2 + lX := by
    rw [hLdef, hlXdef, h2X, Real.log_mul (by norm_num) hX0.ne']
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  have hlog20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := by rw [hLsplit]; linarith
  have hcl : 2 ≤ c * lX := by
    have := mul_le_mul_of_nonneg_left hlX hc0.le
    rwa [mul_div_cancel₀ (2 : ℝ) hc0.ne'] at this
  have hcL : c * lX ≤ c * L := mul_le_mul_of_nonneg_left (by rw [hLsplit]; linarith) hc0.le
  -- the two spacings
  set g0 := (1 - c) * lX with hg0
  set g1 := (1 + c) * L with hg1
  have hg00 : 0 ≤ g0 := mul_nonneg (by linarith) hlX0.le
  have hg0pos : 0 < g0 := by
    rw [hg0]
    exact mul_pos (by linarith) hlX0
  have hg1le : g1 ≤ 2 * L := by rw [hg1]; nlinarith
  have hD : g1 - g0 ≤ 2 + 2 * (c * L) := by
    have e : g1 - g0 = (1 + c) * Real.log 2 + 2 * (c * lX) := by rw [hg1, hg0, hLsplit]; ring
    have h1 : (1 + c) * Real.log 2 ≤ 2 := by nlinarith
    rw [e]; linarith
  have hg1nn : 0 ≤ g1 := by rw [hg1]; exact mul_nonneg (by linarith) hL0.le
  -- the primes between X and 2X
  set P := (Finset.Ioc X (2 * X)).filter Nat.Prime with hPdef
  have hPmem : ∀ p ∈ P, X < p ∧ p ≤ 2 * X ∧ p.Prime := by
    intro p hp
    rw [hPdef, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  -- every prime of P is at least g0 below any larger prime
  have hlogp : ∀ p ∈ P, lX ≤ Real.log p := by
    intro p hp
    have : (X : ℝ) ≤ p := by exact_mod_cast (hPmem p hp).1.le
    exact Real.log_le_log hX0 this
  have hsepg0 : ∀ p ∈ P, ∀ r : ℕ, r.Prime → p < r → g0 ≤ (r : ℝ) - p := by
    intro p hp r hr hpr
    have h1 := hgap p (le_trans hMX (hPmem p hp).1.le) (hPmem p hp).2.2 r hr hpr
    have h2 : g0 ≤ (1 - c) * Real.log p :=
      mul_le_mul_of_nonneg_left (hlogp p hp) (by linarith)
    linarith
  -- S: the primes of P whose next prime is within g1; T: the rest
  have hST : ((P.filter (near_next g1)).card : ℝ) + (P.filter (fun p => ¬ near_next g1 p)).card
      = P.card := by
    have := Finset.card_filter_add_card_filter_not (s := P) (near_next g1)
    exact_mod_cast this
  -- P is not empty
  have hPpos : 0 < (P.card : ℝ) := by
    have h1 : 0 < (1 - 5 * (c / 20)) * X / L := by
      apply div_pos _ hL0
      apply mul_pos _ hX0
      linarith
    linarith
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hPpos
  -- separated sum
  have hsep : ∀ p ∈ P, ∀ q ∈ P, p < q →
      (p : ℝ) + (fun n => if near_next g1 n then g0 else g1) p ≤ q := by
    intro p hp q hq hpq
    have hq' := (hPmem q hq).2.2
    dsimp only
    by_cases hQp : near_next g1 p
    · rw [if_pos hQp]
      linarith [hsepg0 p hp q hq' hpq]
    · rw [if_neg hQp]
      by_contra hlt
      push Not at hlt
      exact hQp ⟨q, hq', hpq, hlt.le⟩
  obtain ⟨m, hmP, hmmax⟩ := Finset.exists_max_image P id hPne
  have hsum0 := separated_sum_aux (fun n => if near_next g1 n then g0 else g1) P hsep X
    (fun p hp => (hPmem p hp).1.le) m hmP hmmax
  have hsum : ∑ p ∈ P, (if near_next g1 p then g0 else g1)
      ≤ ((m : ℝ) - X) + (if near_next g1 m then g0 else g1) := hsum0
  have hm2X : (m : ℝ) ≤ 2 * X := by exact_mod_cast (hPmem m hmP).2.1
  have hspm : (if near_next g1 m then g0 else g1) ≤ g1 := by
    split_ifs
    · rw [hg0, hg1]
      have h1 : (1 - c) * lX ≤ (1 - c) * L :=
        mul_le_mul_of_nonneg_left (by rw [hLsplit]; linarith) (by linarith)
      have h2 : (1 - c) * L ≤ (1 + c) * L := mul_le_mul_of_nonneg_right (by linarith) hL0.le
      linarith
    · exact le_rfl
  have hsumeq : ∑ p ∈ P, (if near_next g1 p then g0 else g1)
      = g0 * (P.filter (near_next g1)).card + g1 * (P.filter (fun p => ¬ near_next g1 p)).card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hF1 : g0 * (P.filter (near_next g1)).card + g1 * (P.filter (fun p => ¬ near_next g1 p)).card
      ≤ X + g1 := by
    rw [← hsumeq]; linarith
  -- the band of gaps
  set H := Finset.Icc ⌈g0⌉₊ ⌊g1⌋₊ with hHdef
  have hceil1 : 1 ≤ ⌈g0⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hg0pos).ne'
  have hHsub : H ⊆ Finset.Ioc 0 ⌊g1⌋₊ := by
    intro h hh
    rw [hHdef, Finset.mem_Icc] at hh
    rw [Finset.mem_Ioc]
    omega
  -- |S| is at most the prime pairs at the gaps of the band
  have hScard : ((P.filter (near_next g1)).card : ℝ) ≤ ∑ h ∈ H, (gap_pair_count h (2 * X) : ℝ) := by
    have hsub : P.filter (near_next g1) ⊆ H.biUnion
        (fun h => (Finset.Ioc 0 (2 * X)).filter (fun n => n.Prime ∧ (n + h).Prime)) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨r, hr, hpr, hrg⟩ := hp.2
      have hpP := hPmem p hp.1
      rw [Finset.mem_biUnion]
      refine ⟨r - p, ?_, ?_⟩
      · rw [hHdef, Finset.mem_Icc]
        have hcast : ((r - p : ℕ) : ℝ) = (r : ℝ) - p := by rw [Nat.cast_sub hpr.le]
        constructor
        · apply Nat.ceil_le.mpr
          rw [hcast]
          exact hsepg0 p hp.1 r hr hpr
        · apply Nat.le_floor
          rw [hcast]
          linarith
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨hpP.2.2.pos, hpP.2.1⟩, hpP.2.2, ?_⟩
        rw [Nat.add_sub_cancel' hpr.le]
        exact hr
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ((P.filter (near_next g1)).card : ℝ) ≤ ((∑ h ∈ H, ((Finset.Ioc 0 (2 * X)).filter
        (fun n => n.Prime ∧ (n + h).Prime)).card : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sum] at h2
    exact h2
  -- each gap: Selberg's bound
  have hpairs : ∑ h ∈ H, (gap_pair_count h (2 * X) : ℝ)
      ≤ (80000 * X / L ^ 2) * ∑ h ∈ H, pair_factor h := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h hh
    have hh1 : 0 < h := by
      rw [hHdef, Finset.mem_Icc] at hh
      omega
    have := hsel h (2 * X) hh1 hX8
    rw [← hLdef] at this
    calc (gap_pair_count h (2 * X) : ℝ) ≤ 40000 * pair_factor h * ((2 * X : ℕ) : ℝ) / L ^ 2 := this
      _ = 80000 * X / L ^ 2 * pair_factor h := by rw [h2X]; ring
  -- the band's sum of the pair factor
  have hHcard : (H.card : ℝ) ≤ g1 - g0 + 1 := by
    rw [hHdef, Nat.card_Icc]
    have hf : (⌊g1⌋₊ : ℝ) ≤ g1 := Nat.floor_le hg1nn
    have hc : g0 ≤ (⌈g0⌉₊ : ℝ) := Nat.le_ceil _
    by_cases hAB : ⌈g0⌉₊ ≤ ⌊g1⌋₊ + 1
    · have : ((⌊g1⌋₊ + 1 - ⌈g0⌉₊ : ℕ) : ℝ) = (⌊g1⌋₊ : ℝ) + 1 - ⌈g0⌉₊ := by
        rw [Nat.cast_sub hAB]; push_cast; ring
      rw [this]; linarith
    · have : ⌊g1⌋₊ + 1 - ⌈g0⌉₊ = 0 := by omega
      rw [this, Nat.cast_zero]; linarith
  have hband := band_sum_le hC t ht0 H ⌊g1⌋₊ hHsub
  have hfl : (⌊g1⌋₊ : ℝ) ≤ g1 := Nat.floor_le hg1nn
  have hSig : ∑ h ∈ H, pair_factor h ≤ (C + 5 / 2) * t * L := by
    have h1 : t / 2 * (C * ⌊g1⌋₊) ≤ t * C * L := by
      have : t / 2 * C * ⌊g1⌋₊ ≤ t / 2 * C * (2 * L) :=
        mul_le_mul_of_nonneg_left (hfl.trans hg1le)
          (mul_nonneg (div_nonneg ht0.le (by norm_num)) hC0.le)
      nlinarith
    have h2 : (H.card : ℝ) / (2 * t) ≤ 5 / 2 * t * L := by
      rw [div_le_iff₀ (by linarith)]
      have hK : (H.card : ℝ) ≤ 5 * (c * L) := by
        have : (1 : ℝ) ≤ c * L := by linarith
        linarith
      have e : 5 / 2 * t * L * (2 * t) = 5 * (c * L) := by rw [hcdef]; ring
      rw [e]; exact hK
    linarith
  -- |S| · L ≤ 80000 (C + 5/2) t X
  have hSL : ((P.filter (near_next g1)).card : ℝ) * L ≤ 80000 * ((C + 5 / 2) * t) * X := by
    have h1 : ((P.filter (near_next g1)).card : ℝ) ≤ 80000 * X / L ^ 2 * ((C + 5 / 2) * t * L) := by
      have := mul_le_mul_of_nonneg_left hSig (by positivity : (0 : ℝ) ≤ 80000 * X / L ^ 2)
      linarith [hScard, hpairs]
    have hLne : L ≠ 0 := hL0.ne'
    have e : 80000 * X / L ^ 2 * ((C + 5 / 2) * t * L) * L = 80000 * ((C + 5 / 2) * t) * X := by
      field_simp
      try ring
    have := mul_le_mul_of_nonneg_right h1 hL0.le
    linarith
  -- the penalty: (g1 − g0) |S| ≤ 0.08 c X
  have hpen : (g1 - g0) * (P.filter (near_next g1)).card ≤ 8 / 100 * c * X := by
    have hS0 : (0 : ℝ) ≤ (P.filter (near_next g1)).card := Nat.cast_nonneg _
    have h1 : (g1 - g0) * (P.filter (near_next g1)).card ≤ (4 * (c * L)) * (P.filter (near_next g1)).card :=
      mul_le_mul_of_nonneg_right (by linarith) hS0
    have h2 : (4 * (c * L)) * (P.filter (near_next g1)).card = 4 * c * (((P.filter (near_next g1)).card : ℝ) * L) := by ring
    have h3 : 4 * c * (((P.filter (near_next g1)).card : ℝ) * L) ≤ 4 * c * (80000 * ((C + 5 / 2) * t) * X) :=
      mul_le_mul_of_nonneg_left hSL (by linarith)
    have h4 : (C + 5 / 2) * t ≤ 1 / 4000000 := by
      rw [← htC]; nlinarith
    have h5 : 4 * c * (80000 * ((C + 5 / 2) * t) * X) ≤ 4 * c * (80000 * (1 / 4000000) * X) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply mul_le_mul_of_nonneg_right _ hX0.le
      linarith
    have e : 4 * c * (80000 * (1 / 4000000) * X) = 8 / 100 * c * X := by ring
    linarith
  -- the prime number theorem: |P| L ≥ (1 − c/4) X
  have hPL : (1 - c / 4) * X ≤ (P.card : ℝ) * L := by
    rw [div_le_iff₀ hL0] at hPNT
    linarith
  -- g1 |P| ≥ (1 + c/2) X
  have hgain : (1 + c / 2) * X ≤ g1 * P.card := by
    have h1 : (1 + c) * ((1 - c / 4) * X) ≤ (1 + c) * ((P.card : ℝ) * L) :=
      mul_le_mul_of_nonneg_left hPL (by linarith)
    have h2 : 0 ≤ c * (1 - c) * X := mul_nonneg (mul_nonneg hc0.le (by linarith)) hX0.le
    have e : g1 * P.card = (1 + c) * ((P.card : ℝ) * L) := by rw [hg1]; ring
    rw [e]
    nlinarith
  -- adding up
  have hfin : g1 * P.card ≤ X + g1 + 8 / 100 * c * X := by
    have e : g1 * P.card = g0 * (P.filter (near_next g1)).card + g1 * (P.filter (fun p => ¬ near_next g1 p)).card + (g1 - g0) * (P.filter (near_next g1)).card := by
      rw [← hST]; ring
    rw [e]; linarith
  have hcX : 0 < c * X := mul_pos hc0 hX0
  linarith

/-- The claim `erdos_small_gaps`, from the prime number theorem, Selberg's pair bound at every gap,
and the second moment of the pair factor. -/
theorem erdos_small_gaps_step (hpnt : prime_number_theorem) (hsel : selberg_gap_bound)
    (hsm : pair_factor_second_moment) : erdos_small_gaps := by
  obtain ⟨C, hC0, hC⟩ := hsm
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 1 / (4000000 * (C + 3)) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = t ^ 2 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [htdef]; apply div_pos one_pos; linarith
  have hc0 : 0 < c := by rw [hcdef]; exact pow_pos ht0 2
  have hc1 : c ≤ 1 := by
    have : t ≤ 1 := by
      rw [htdef, div_le_one (by linarith)]
      nlinarith
    rw [hcdef]; nlinarith
  refine ⟨c, hc0, fun M => ?_⟩
  by_contra hno
  -- past M, no prime has another prime closer than (1 − c) log p
  have hgap : ∀ p : ℕ, M ≤ p → p.Prime → ∀ r : ℕ, r.Prime → p < r →
      (1 - c) * Real.log p ≤ (r : ℝ) - p := by
    intro p hMp hp r hr hpr
    by_contra hlt
    push Not at hlt
    classical
    have hex : ∃ q, p < q ∧ q.Prime := ⟨r, hpr, hr⟩
    have hq := Nat.find_spec hex
    have hqr : Nat.find hex ≤ r := Nat.find_min' hex ⟨hpr, hr⟩
    apply hno
    refine ⟨p, Nat.find hex, hMp, hp, hq.2, hq.1, fun r' h1 h2 hr' => ?_, ?_⟩
    · exact Nat.find_min hex h2 ⟨h1, hr'⟩
    · have hcast : ((Nat.find hex - p : ℕ) : ℝ) = (Nat.find hex : ℝ) - p := by
        rw [Nat.cast_sub hq.1.le]
      have : (Nat.find hex : ℝ) ≤ r := by exact_mod_cast hqr
      rw [hcast]; linarith
  -- choose X
  obtain ⟨X0, hX0⟩ := pnt_window hpnt (c / 20) (by linarith) (by linarith)
  have hlo := Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < c / 64 by linarith)
  obtain ⟨y0, hy0⟩ := Filter.eventually_atTop.mp hlo
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ,
      X = max (max M X0) ⌈max (max y0 ((5184 : ℝ) ^ 8)) (Real.exp (2 / c))⌉₊ := ⟨_, rfl⟩
  have hMX : M ≤ X := by rw [hXdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hX0X : X0 ≤ X := by rw [hXdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hXc : max (max y0 ((5184 : ℝ) ^ 8)) (Real.exp (2 / c)) ≤ (X : ℝ) := by
    have h1 := Nat.le_ceil (max (max y0 ((5184 : ℝ) ^ 8)) (Real.exp (2 / c)))
    have h2 : ⌈max (max y0 ((5184 : ℝ) ^ 8)) (Real.exp (2 / c))⌉₊ ≤ X := by
      rw [hXdef]; exact le_max_right _ _
    have h3 : (⌈max (max y0 ((5184 : ℝ) ^ 8)) (Real.exp (2 / c))⌉₊ : ℝ) ≤ X := by
      exact_mod_cast h2
    linarith
  have hy0X : y0 ≤ (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hXc
  have h8X : (5184 : ℝ) ^ 8 ≤ (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hXc
  have hexpX : Real.exp (2 / c) ≤ (X : ℝ) := le_trans (le_max_right _ _) hXc
  have hX0' : (0 : ℝ) < X := lt_of_lt_of_le (Real.exp_pos _) hexpX
  have h2X : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
  have hX8 : (5184 : ℝ) ^ 8 ≤ ((2 * X : ℕ) : ℝ) := by rw [h2X]; linarith
  -- log 2X ≤ c X / 32
  have hLsmall : Real.log ((2 * X : ℕ) : ℝ) ≤ c * X / 32 := by
    have h := hy0 ((2 * X : ℕ) : ℝ) (by rw [h2X]; linarith)
    have hpos : (0 : ℝ) < ((2 * X : ℕ) : ℝ) := by rw [h2X]; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_pos hpos] at h
    have hl := le_abs_self (Real.log ((2 * X : ℕ) : ℝ))
    rw [h2X] at h hl ⊢
    linarith
  exact no_small_gaps_false hsel hC0 hC t c htdef hcdef M X hgap hMX hX8 hexpX hLsmall
    (hX0 X hX0X)

end RNS.ErdosSmallGaps

#print axioms RNS.ErdosSmallGaps.erdos_small_gaps_step
