/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunTwinCount.Conclusions
import Mathlib.Data.Nat.Count                          -- `Nat.count_add`, `Nat.count_monotone`
import Mathlib.Data.ZMod.Basic                         -- `ZMod.chineseRemainder`, `ZMod.val_natCast`
import Mathlib.Algebra.Field.ZMod                      -- `ZMod p` is a field for prime `p`
import Mathlib.SetTheory.Cardinal.Finite               -- `Nat.card_congr`, `Nat.card_prod`
import Mathlib.Data.Nat.GCD.BigOperators               -- `Nat.Coprime.prod_right`
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset -- `Finset.prod_pos`
import Mathlib.Algebra.Group.Units.Equiv               -- `Equiv.addRight`
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Proofs for BrunTwinCount

Imports claims only, never other nodes' proofs. Rests on no other node.

Built clean by `lake build RNSSolutions` on 2026-11-06; `#print axioms` shows only
the standard three.

Idea, in four pieces.

* Shift. The positions 1 to `N` with a property are the positions 0 to
  `N - 1` with the property moved up by one, so the count is Mathlib's
  `Nat.count` of the moved property.
* One cycle at a time. If the property repeats with the cycle, then a full
  cycle followed by any stretch counts the cycle plus the stretch
  (`Nat.count_add`). So the count up to `N` is the number of full cycles
  times the count in one cycle, plus the count in the leftover piece, which
  is between zero and the count in one cycle.
* One cycle is the residues. Sending a position to its residue matches one
  cycle with the residues of the product; the twin condition becomes a
  residue times the residue two further on being zero.
* Split by wheels. The Chinese Remainder Theorem turns residues of a product
  of two coprime numbers into pairs of residues, so the number of twin
  roots multiplies. For a prime wheel the residues form a field, and the
  roots are zero and minus two: one root for the wheel at 2, two otherwise.
-/

namespace RNS.BrunTwinCount

/-! ### Shift and one cycle at a time -/

/-- **Routine.**

The positions 1 to `N` with a property, counted by `Nat.count` of the
property moved up by one. -/
theorem ioc_count_eq (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ((Finset.Ioc 0 N).filter P).card = Nat.count (fun k => P (k + 1)) N := by
  rw [Nat.count_eq_card_filter_range]
  -- Match m (from 1 to N) with k = m − 1 (from 0 to N − 1).
  apply Finset.card_nbij' (fun m => m - 1) (fun k => k + 1)
  -- m goes to m − 1, which is below N and satisfies the shifted property;
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    have h : m - 1 + 1 = m := by omega
    show m - 1 < N ∧ P (m - 1 + 1)
    refine ⟨by omega, ?_⟩
    rw [h]
    exact h3
  -- k goes back to k + 1, which is between 1 and N;
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨h1, h2⟩ := hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
    show (0 < k + 1 ∧ k + 1 ≤ N) ∧ P (k + 1)
    exact ⟨⟨by omega, by omega⟩, h2⟩
  -- and the two moves undo each other.
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨h1, _⟩, _⟩ := hm
    show m - 1 + 1 = m
    omega
  · intro k _
    show k + 1 - 1 = k
    omega

/-- **Routine.**

A full cycle followed by any stretch counts the cycle plus the stretch. -/
theorem count_period_add (Q : ℕ → Prop) [DecidablePred Q] (d : ℕ)
    (hQ : ∀ k, Q (d + k) ↔ Q k) (N : ℕ) :
    Nat.count Q (d + N) = Nat.count Q d + Nat.count Q N := by
  -- Count up to d and then the next N; the next N behave like the first N because the property
  -- repeats.
  rw [Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
    Finset.filter_congr (fun k _ => hQ k)]

/-- **Routine.**

A number of full cycles followed by a stretch. -/
theorem count_period_mul (Q : ℕ → Prop) [DecidablePred Q] (d : ℕ)
    (hQ : ∀ k, Q (d + k) ↔ Q k) (q r : ℕ) :
    Nat.count Q (q * d + r) = q * Nat.count Q d + Nat.count Q r := by
  -- Build up the number of cycles q.
  induction q with
  | zero => simp
  -- One more cycle adds one cycle's count.
  | succ q ih =>
    rw [show (q + 1) * d + r = d + (q * d + r) by ring, count_period_add Q d hQ, ih]
    ring

/-- **Key.**

**The count of a repeating property.** Up to `N` it is `N` times the
count in one cycle divided by the cycle, off by at most the count in one
cycle. -/
theorem count_bound_real (Q : ℕ → Prop) [DecidablePred Q] (d : ℕ) (hd : 0 < d)
    (hQ : ∀ k, Q (d + k) ↔ Q k) (N : ℕ) :
    |(Nat.count Q N : ℝ) - (N : ℝ) * (Nat.count Q d : ℝ) / (d : ℝ)|
      ≤ (Nat.count Q d : ℝ) := by
  -- N = (N / d) full cycles plus a partial cycle N mod d.
  have hNd : N / d * d + N % d = N := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod N d
  -- So the count is (N / d) × (one cycle's count) + (the partial count).
  have hsplit : Nat.count Q N = N / d * Nat.count Q d + Nat.count Q (N % d) := by
    have h := count_period_mul Q d hQ (N / d) (N % d)
    rw [hNd] at h
    exact h
  -- The partial count is at most one cycle's count.
  have hc : Nat.count Q (N % d) ≤ Nat.count Q d :=
    Nat.count_monotone Q (Nat.mod_lt N hd).le
  have hc' : (Nat.count Q (N % d) : ℝ) ≤ (Nat.count Q d : ℝ) := by exact_mod_cast hc
  -- It is not negative,
  have hc0 : (0 : ℝ) ≤ (Nat.count Q (N % d) : ℝ) := Nat.cast_nonneg _
  -- d is positive,
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  -- and the partial length is at most d.
  have hb : ((N % d : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.mod_lt N hd).le
  have hR0 : (0 : ℝ) ≤ (Nat.count Q d : ℝ) := Nat.cast_nonneg _
  -- So the partial share (N mod d) × (cycle count) / d is between 0 and the cycle count.
  have ht0 : (0 : ℝ) ≤ ((N % d : ℕ) : ℝ) * (Nat.count Q d : ℝ) / (d : ℝ) := by positivity
  have ht1 : ((N % d : ℕ) : ℝ) * (Nat.count Q d : ℝ) / (d : ℝ) ≤ (Nat.count Q d : ℝ) := by
    rw [div_le_iff₀ hdR]
    nlinarith [mul_le_mul_of_nonneg_left hb hR0]
  -- N × (cycle count) / d = (N / d) × (cycle count) + (partial share).
  have hN : (N : ℝ) = ((N / d : ℕ) : ℝ) * (d : ℝ) + ((N % d : ℕ) : ℝ) := by
    exact_mod_cast hNd.symm
  have heq : (N : ℝ) * (Nat.count Q d : ℝ) / (d : ℝ)
      = ((N / d : ℕ) : ℝ) * (Nat.count Q d : ℝ)
        + ((N % d : ℕ) : ℝ) * (Nat.count Q d : ℝ) / (d : ℝ) := by
    rw [hN]
    field_simp <;> ring
  -- Substitute: the error is (partial count) − (partial share), which lies between −(cycle count)
  -- and (cycle count).
  rw [hsplit]
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-! ### One cycle is the residues -/

/-- **Routine.**

The twin condition repeats with the cycle. -/
theorem twin_periodic (d k : ℕ) :
    d ∣ (d + k + 1) * (d + k + 1 + 2) ↔ d ∣ (k + 1) * (k + 1 + 2) := by
  -- (d + k + 1)(d + k + 3) = d × (...) + (k + 1)(k + 3).
  have h : (d + k + 1) * (d + k + 1 + 2) = d * (d + 2 * k + 4) + (k + 1) * (k + 1 + 2) := by
    ring
  rw [h]
  -- Adding a multiple of d does not change divisibility by d.
  exact Nat.dvd_add_right (dvd_mul_right d _)

/-- **Step.**

The twin positions in one cycle match the twin roots among the residues. -/
theorem twin_period_count (d : ℕ) (hd : 0 < d) :
    Nat.count (fun k => d ∣ (k + 1) * (k + 1 + 2)) d =
      Nat.card {x : ZMod d // x * (x + 2) = 0} := by
  have : NeZero d := ⟨hd.ne'⟩
  -- Shift the roots by 1: roots of x(x + 2) match roots of (x + 1)(x + 3).
  have e1 : Nat.card {x : ZMod d // x * (x + 2) = 0} =
      Nat.card {x : ZMod d // (x + 1) * (x + 1 + 2) = 0} :=
    (Nat.card_congr (Equiv.subtypeEquiv (Equiv.addRight (1 : ZMod d)) (fun x => Iff.rfl))).symm
  -- Match each k below d with its position on the cycle.
  rw [e1, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.count_eq_card_filter_range]
  apply Finset.card_nbij' (fun k : ℕ => (k : ZMod d)) (fun x : ZMod d => x.val)
  -- A counted k gives a root.
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter] at hk
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := (ZMod.natCast_eq_zero_iff ((k + 1) * (k + 1 + 2)) d).mpr hk.2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
    exact h
  -- A root gives a counted k (its value below d).
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    show d ∣ (x.val + 1) * (x.val + 1 + 2)
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    exact hx.2
  -- The two moves undo each other.
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
    show ((k : ZMod d)).val = k
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk.1]
  · intro x _
    show ((x.val : ℕ) : ZMod d) = x
    exact ZMod.natCast_zmod_val x

/-! ### Split by wheels -/

/-- **Step.**

The twin roots of a product of two coprime numbers are pairs of twin roots
(Chinese Remainder Theorem). -/
theorem twin_roots_mul (m n : ℕ) (h : m.Coprime n) :
    Nat.card {x : ZMod (m * n) // x * (x + 2) = 0} =
      Nat.card {x : ZMod m // x * (x + 2) = 0} * Nat.card {x : ZMod n // x * (x + 2) = 0} := by
  -- The Chinese Remainder Theorem e: the cycle m n is the same as pairs (position on m, position on
  -- n).
  let e := ZMod.chineseRemainder h
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv e.toEquiv
    (q := fun y : ZMod m × ZMod n => y.1 * (y.1 + 2) = 0 ∧ y.2 * (y.2 + 2) = 0) ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun a : ZMod m => a * (a + 2) = 0)
      (q := fun b : ZMod n => b * (b + 2) = 0))
  -- e respects multiplication and addition, so x(x + 2) maps to the pair of the same expressions,
  intro x
  have hx : e (x * (x + 2)) = e x * (e x + 2) := by
    rw [map_mul, map_add, map_ofNat]
  show x * (x + 2) = 0 ↔ (e x).1 * ((e x).1 + 2) = 0 ∧ (e x).2 * ((e x).2 + 2) = 0
  -- and x(x + 2) = 0 exactly when both parts are 0.
  rw [← e.injective.eq_iff, map_zero, hx, Prod.ext_iff]
  exact Iff.rfl

/-- **Routine.**

One cycle of the empty product has one twin root. -/
theorem twin_roots_one : Nat.card {x : ZMod 1 // x * (x + 2) = 0} = 1 := by
  -- The cycle of length 1 has one position, and it is a root.
  haveI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)), Nat.card_zmod]

/-- **Step.**

A prime wheel has the twin roots zero and minus two: one root for the
wheel at 2, two for every other wheel. -/
theorem twin_roots_prime (p : ℕ) (hp : p.Prime) :
    Nat.card {x : ZMod p // x * (x + 2) = 0} = if p = 2 then 1 else 2 := by
  -- The positions form a field.
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- The roots are 0 and −2.
  have hset : (Finset.univ.filter (fun x : ZMod p => x * (x + 2) = 0)) = {0, -2} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero, add_eq_zero_iff_eq_neg]
  rw [hset]
  -- On the wheel 2, −2 = 0, so there is one root.
  split_ifs with h2
  · subst h2
    have h2z : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
    have h2z' : (2 : ZMod 2) = 0 := by exact_mod_cast h2z
    have h : (-2 : ZMod 2) = 0 := by rw [h2z', neg_zero]
    rw [h]
    simp
  -- On another wheel, 0 and −2 are different (otherwise the wheel would divide 2),
  · have hne : (0 : ZMod p) ≠ -2 := by
      intro h
      rw [eq_comm, neg_eq_zero] at h
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h2'
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2')
    -- so there are two roots.
    exact Finset.card_pair_eq_two_iff.mpr hne

/-- **Step.**

The twin roots of one cycle of a product of distinct prime wheels number
`twin_rho`. -/
theorem twin_roots_prod (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    Nat.card {x : ZMod (D.prod id) // x * (x + 2) = 0} = twin_rho D := by
  -- Add the wheels one at a time.
  induction D using Finset.induction_on with
  -- No wheels: one root, and the empty product of root counts is 1.
  | empty =>
    rw [Finset.prod_empty, twin_roots_one]
    simp [twin_rho]
  -- Adding a prime a.
  | insert a s ha ih =>
    have haP : a.Prime := hD a (Finset.mem_insert_self a s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hD q (Finset.mem_insert_of_mem hq)
    -- The cycle becomes a × (old cycle),
    have hprod : (insert a s).prod id = a * s.prod id := Finset.prod_insert ha
    -- and a shares no factor with the old cycle (different primes).
    have hcop : a.Coprime (s.prod id) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqa : a ≠ q := fun h => ha (by rw [h]; exact hq)
      exact (Nat.coprime_primes haP (hsP q hq)).mpr hqa
    -- So the roots multiply: (roots on a) × (old roots).
    rw [hprod, twin_roots_mul a (s.prod id) hcop, twin_roots_prime a haP, ih hsP]
    simp only [twin_rho, Finset.prod_insert ha]

/-! ### The twin multiples count -/

/-- The claim `twin_multiples_count`. -/
theorem twin_multiples_count_holds : twin_multiples_count := by
  -- Take prime wheels and N.
  intro D N hD
  -- Their product is positive.
  have hd : 0 < D.prod id := Finset.prod_pos (fun p hp => (hD p hp).pos)
  -- Count the positions 1 to N as Nat.count of the shifted property.
  have hcount : ((Finset.Ioc 0 N).filter (fun m => D.prod id ∣ m * (m + 2))).card
      = Nat.count (fun k => D.prod id ∣ (k + 1) * (k + 1 + 2)) N :=
    ioc_count_eq (fun m => D.prod id ∣ m * (m + 2)) N
  -- One cycle holds exactly twin_rho of them.
  have hper := twin_period_count (D.prod id) hd
  rw [twin_roots_prod D hD] at hper
  -- The repeating-count bound with that cycle count.
  have hb := count_bound_real (fun k => D.prod id ∣ (k + 1) * (k + 1 + 2)) (D.prod id) hd
    (fun k => twin_periodic (D.prod id) k) N
  rw [hper] at hb
  rw [hcount]
  exact hb

/-! ### Any shift

The same count for `m (m + c)`. For a prime wheel the roots are zero and
minus `c`: one root when the wheel divides `c`, two otherwise. -/

/-- **Routine.** The condition for m(m + c) repeats with the cycle. -/
theorem shift_periodic (d c k : ℕ) :
    d ∣ (d + k + 1) * (d + k + 1 + c) ↔ d ∣ (k + 1) * (k + 1 + c) := by
  -- (d + k + 1)(d + k + 1 + c) = d × (...) + (k + 1)(k + 1 + c).
  have h : (d + k + 1) * (d + k + 1 + c) = d * (d + 2 * k + 2 + c) + (k + 1) * (k + 1 + c) := by
    ring
  rw [h]
  exact Nat.dvd_add_right (dvd_mul_right d _)

/-- **Step.** In one cycle, the count matches the roots of x(x + c). -/
theorem shift_period_count (d c : ℕ) (hd : 0 < d) :
    Nat.count (fun k => d ∣ (k + 1) * (k + 1 + c)) d =
      Nat.card {x : ZMod d // x * (x + c) = 0} := by
  have : NeZero d := ⟨hd.ne'⟩
  -- Shift the roots by 1.
  have e1 : Nat.card {x : ZMod d // x * (x + c) = 0} =
      Nat.card {x : ZMod d // (x + 1) * (x + 1 + c) = 0} :=
    (Nat.card_congr (Equiv.subtypeEquiv (Equiv.addRight (1 : ZMod d)) (fun x => Iff.rfl))).symm
  rw [e1, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.count_eq_card_filter_range]
  -- Match each k below d with its position on the cycle, as for the twin case.
  apply Finset.card_nbij' (fun k : ℕ => (k : ZMod d)) (fun x : ZMod d => x.val)
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter] at hk
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := (ZMod.natCast_eq_zero_iff ((k + 1) * (k + 1 + c)) d).mpr hk.2
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
    exact h
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    show d ∣ (x.val + 1) * (x.val + 1 + c)
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    exact hx.2
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
    show ((k : ZMod d)).val = k
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk.1]
  · intro x _
    show ((x.val : ℕ) : ZMod d) = x
    exact ZMod.natCast_zmod_val x

/-- **Step.** The roots of x(x + c) on m n are pairs of roots on m and on n (Chinese Remainder
Theorem). -/
theorem shift_roots_mul (m n c : ℕ) (h : m.Coprime n) :
    Nat.card {x : ZMod (m * n) // x * (x + c) = 0} =
      Nat.card {x : ZMod m // x * (x + c) = 0} * Nat.card {x : ZMod n // x * (x + c) = 0} := by
  -- The Chinese Remainder Theorem e.
  let e := ZMod.chineseRemainder h
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv e.toEquiv
    (q := fun y : ZMod m × ZMod n => y.1 * (y.1 + c) = 0 ∧ y.2 * (y.2 + c) = 0) ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun a : ZMod m => a * (a + c) = 0)
      (q := fun b : ZMod n => b * (b + c) = 0))
  intro x
  -- e respects the expression x(x + c), and it is 0 exactly when both parts are.
  have hx : e (x * (x + c)) = e x * (e x + c) := by
    rw [map_mul, map_add, map_natCast]
  show x * (x + c) = 0 ↔ (e x).1 * ((e x).1 + c) = 0 ∧ (e x).2 * ((e x).2 + c) = 0
  rw [← e.injective.eq_iff, map_zero, hx, Prod.ext_iff]
  simp

/-- **Routine.** The cycle of length 1 has one root. -/
theorem shift_roots_one (c : ℕ) : Nat.card {x : ZMod 1 // x * (x + c) = 0} = 1 := by
  haveI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)), Nat.card_zmod]

/-- **Step.** A prime wheel has the roots 0 and −c: one if it divides c, two otherwise. -/
theorem shift_roots_prime (p c : ℕ) (hp : p.Prime) :
    Nat.card {x : ZMod p // x * (x + c) = 0} = if p ∣ c then 1 else 2 := by
  -- The positions form a field.
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- The roots are 0 and −c.
  have hset : (Finset.univ.filter (fun x : ZMod p => x * (x + c) = 0)) = {0, -(c : ZMod p)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero, add_eq_zero_iff_eq_neg]
  rw [hset]
  -- If the wheel divides c, −c = 0 and there is one root.
  split_ifs with hpc
  · have hc : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).mpr hpc
    rw [hc, neg_zero]
    simp
  -- Otherwise 0 and −c are different, so two roots.
  · have hne : (0 : ZMod p) ≠ -(c : ZMod p) := by
      intro h
      rw [eq_comm, neg_eq_zero, ZMod.natCast_eq_zero_iff] at h
      exact hpc h
    exact Finset.card_pair_eq_two_iff.mpr hne

/-- **Step.** The roots on one cycle of a product of different prime wheels number shift_rho. -/
theorem shift_roots_prod (D : Finset ℕ) (c : ℕ) (hD : ∀ p ∈ D, p.Prime) :
    Nat.card {x : ZMod (D.prod id) // x * (x + c) = 0} = shift_rho c D := by
  -- Add the wheels one at a time.
  induction D using Finset.induction_on with
  -- No wheels: one root.
  | empty =>
    rw [Finset.prod_empty, shift_roots_one]
    simp [shift_rho]
  -- Adding a prime a, which shares no factor with the old cycle:
  | insert a s ha ih =>
    have haP : a.Prime := hD a (Finset.mem_insert_self a s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hD q (Finset.mem_insert_of_mem hq)
    have hprod : (insert a s).prod id = a * s.prod id := Finset.prod_insert ha
    have hcop : a.Coprime (s.prod id) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hqa : a ≠ q := fun h => ha (by rw [h]; exact hq)
      exact (Nat.coprime_primes haP (hsP q hq)).mpr hqa
    -- the roots multiply.
    rw [hprod, shift_roots_mul a (s.prod id) c hcop, shift_roots_prime a c haP, ih hsP]
    simp only [shift_rho, Finset.prod_insert ha]

/-- The claim `shift_multiples_count`: the same argument as the twin count. -/
theorem shift_multiples_count_holds : shift_multiples_count := by
  intro D c N hD
  -- The product is positive.
  have hd : 0 < D.prod id := Finset.prod_pos (fun p hp => (hD p hp).pos)
  -- Count the positions as Nat.count of the shifted property.
  have hcount : ((Finset.Ioc 0 N).filter (fun m => D.prod id ∣ m * (m + c))).card
      = Nat.count (fun k => D.prod id ∣ (k + 1) * (k + 1 + c)) N :=
    ioc_count_eq (fun m => D.prod id ∣ m * (m + c)) N
  -- One cycle holds shift_rho of them.
  have hper := shift_period_count (D.prod id) c hd
  rw [shift_roots_prod D c hD] at hper
  -- The repeating-count bound.
  have hb := count_bound_real (fun k => D.prod id ∣ (k + 1) * (k + 1 + c)) (D.prod id) hd
    (fun k => shift_periodic (D.prod id) c k) N
  rw [hper] at hb
  rw [hcount]
  exact hb

end RNS.BrunTwinCount

#print axioms RNS.BrunTwinCount.twin_multiples_count_holds
#print axioms RNS.BrunTwinCount.shift_multiples_count_holds
