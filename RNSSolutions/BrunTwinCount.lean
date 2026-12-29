/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunTwinCount.Conclusions
import RNSSolutions.Shared.PeriodicCount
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

Idea, in four pieces.

* Counting a repeating property (shared `PeriodicCount`): up to `N` the count
  is the number of full cycles times one cycle's count, plus a leftover piece
  between zero and one cycle's count.
* One cycle is the residues. Sending a position to its residue matches one
  cycle with the residues of the product; the condition for `m (m + c)`
  becomes a residue times the residue `c` further on being zero.
* Split by wheels. The Chinese Remainder Theorem turns residues of a product
  of two coprime numbers into pairs of residues, so the number of roots
  multiplies. For a prime wheel the residues form a field, and the roots are
  zero and minus `c`: one root for a wheel dividing `c`, two otherwise.
* The twin count is the shift 2: a prime wheel divides 2 exactly when it is 2.
-/

namespace RNS.BrunTwinCount

open RNS.PeriodicCount

/-! ### One cycle is the residues, at any shift

The count for `m (m + c)`. For a prime wheel the roots are zero and minus `c`: one root when the
wheel divides `c`, two otherwise. -/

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
  -- (`e.toEquiv x` is `e x` by definition; `show` states the goal with `e x`, which `hx` uses.)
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

/-- The claim `shift_multiples_count`. -/
theorem shift_multiples_count_holds : shift_multiples_count := by
  intro D c N hD
  -- The product is positive.
  have hd : 0 < D.prod id := Finset.prod_pos (fun p hp => (hD p hp).pos)
  -- Count the positions as Nat.count of the shifted property.
  have hcount : ((Finset.Ioc 0 N).filter (fun m => D.prod id ∣ m * (m + c))).card
      = Nat.count (fun k => D.prod id ∣ (k + 1) * (k + 1 + c)) N :=
    card_filter_Ioc_eq_count (fun m => D.prod id ∣ m * (m + c)) N
  -- One cycle holds shift_rho of them.
  have hper := shift_period_count (D.prod id) c hd
  rw [shift_roots_prod D c hD] at hper
  -- The repeating-count bound.
  have hb := count_bound_real (fun k => D.prod id ∣ (k + 1) * (k + 1 + c)) (D.prod id) hd
    (fun k => shift_periodic (D.prod id) c k) N
  rw [hper] at hb
  rw [hcount]
  exact hb

/-! ### The twin multiples count: the shift 2 -/

/-- **Routine.** For prime wheels the twin root count is the root count at shift 2: a prime
divides 2 exactly when it is 2. -/
theorem twin_rho_eq_shift_rho (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    twin_rho D = shift_rho 2 D :=
  Finset.prod_congr rfl fun p hp => by
    simp only [Nat.prime_dvd_prime_iff_eq (hD p hp) Nat.prime_two]

/-- The claim `twin_multiples_count`: the multiples count at shift 2. -/
theorem twin_multiples_count_holds : twin_multiples_count := by
  intro D N hD
  rw [twin_rho_eq_shift_rho D hD]
  exact shift_multiples_count_holds D 2 N hD

end RNS.BrunTwinCount

#print axioms RNS.BrunTwinCount.twin_multiples_count_holds
#print axioms RNS.BrunTwinCount.shift_multiples_count_holds
