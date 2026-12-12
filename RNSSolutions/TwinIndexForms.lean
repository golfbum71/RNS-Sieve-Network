/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import RNSNetwork.Nodes.TwinIndexForms.Conclusions

/-!
# Proofs for TwinIndexForms

Imports claims only; this node rests on no other node.

A form gives a factorization: `6(6xy + x + y) + 1 = (6x + 1)(6y + 1)`,
`6(6xy - x - y) + 1 = (6x - 1)(6y - 1)`, `6(6xy + x - y) - 1 = (6x - 1)(6y + 1)`.
Conversely a composite `6m ± 1` splits as two factors from 2 up; both are
6n±1 numbers, and the remainders of the factors on the cycle of 6 multiply to
the remainder of the product (checked by `decide` on the six residues), which
fixes which form `m` takes.
-/

namespace RNS.TwinIndexForms

/-- The claim `balanced_product`: pure algebra. -/
theorem balanced_product_holds : balanced_product := by
  intro x a b a₁ b₁
  -- Expand both sides.
  ring

/-- **Routine.** Cancel a factor of 6. -/
private theorem six_cancel {a b : Int} (h : 6 * a = 6 * b) : a = b := by omega

/-- **Routine.** A composite number from 2 on splits into two factors, each at least 2. -/
private theorem split_composite (n : Nat) (hn2 : 2 ≤ n) (hnp : ¬ n.Prime) :
    ∃ p e : Nat, n = p * e ∧ 2 ≤ p ∧ 2 ≤ e := by
  have hn1 : n ≠ 1 := by omega
  -- Use its smallest prime factor p,
  have hpp : (Nat.minFac n).Prime := Nat.minFac_prime hn1
  -- which is smaller than the number,
  have hlt : Nat.minFac n < n := (Nat.not_prime_iff_minFac_lt hn2).mp hnp
  -- and the other factor e = n / p.
  refine ⟨Nat.minFac n, n / Nat.minFac n, (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm,
    hpp.two_le, ?_⟩
  have heq : n = Nat.minFac n * (n / Nat.minFac n) :=
    (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
  generalize Nat.minFac n = p at heq hlt ⊢
  generalize n / p = e at heq ⊢
  -- If e were 0 or 1, n would be 0 or p, neither of which fits.
  by_contra hcon
  have hcases : e = 0 ∨ e = 1 := by omega
  rcases hcases with h | h
  · rw [h, Nat.mul_zero] at heq; omega
  · rw [h, Nat.mul_one] at heq; omega

/-- **Routine.** On the cycle of 6, two positions multiplying to 1 are both 1 or both 5; Lean checks
all pairs. -/
private theorem res_one : ∀ u v : ZMod 6, u * v = 1 → (u = 1 ∧ v = 1) ∨ (u = 5 ∧ v = 5) := by
  decide

/-- **Routine.** On the cycle of 6, two positions multiplying to 5 are 1 and 5 in some order; Lean
checks all pairs. -/
private theorem res_five : ∀ u v : ZMod 6, u * v = 5 → (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) := by
  decide

/-- **Routine.** Reading a position on the cycle of 6 as a remainder. -/
private theorem mod_of_res (p : Nat) (c : ZMod 6) (h : (p : ZMod 6) = c) : p % 6 = c.val := by
  rw [← ZMod.val_natCast 6 p, h]

/-- **Routine.** The position 1 reads as remainder 1. -/
private theorem val_one : (1 : ZMod 6).val = 1 := by decide
/-- **Routine.** The position 5 reads as remainder 5. -/
private theorem val_five : (5 : ZMod 6).val = 5 := by decide

/-- **Step.**

A composite `6m + 1` puts `m` in the first or second form. -/
private theorem plus_composite (m : Nat) (hm : 1 ≤ m) (h : ¬ (6 * m + 1).Prime) :
    in_forms m := by
  -- Split 6m + 1 into two factors p and e, each at least 2.
  obtain ⟨p, e, hpe, hp2, he2⟩ := split_composite (6 * m + 1) (by omega) h
  -- Their positions on the cycle of 6 multiply to 1.
  have hres : (p : ZMod 6) * (e : ZMod 6) = 1 := by
    rw [← Nat.cast_mul, ← hpe]
    push_cast
    rw [show (6 : ZMod 6) = 0 by decide]
    ring
  -- And p × e = 6m + 1 as whole numbers with signs.
  have hz : (p : Int) * (e : Int) = 6 * m + 1 := by exact_mod_cast hpe.symm
  -- Two cases.
  rcases res_one _ _ hres with ⟨hu, hv⟩ | ⟨hu, hv⟩
  -- Both factors leave 1: p = 6a + 1, e = 6b + 1,
  · have hp := mod_of_res p _ hu
    have he := mod_of_res e _ hv
    rw [val_one] at hp he
    obtain ⟨a, rfl⟩ : ∃ a, p = 6 * a + 1 := ⟨p / 6, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, e = 6 * b + 1 := ⟨e / 6, by omega⟩
    -- so m = 6ab + a + b, the first form.
    refine ⟨a, b, by omega, by omega, Or.inl ?_⟩
    push_cast at hz
    apply six_cancel
    linear_combination (-1 : Int) * hz
  -- Both factors leave 5: p = 6a + 5, e = 6b + 5,
  · have hp := mod_of_res p _ hu
    have he := mod_of_res e _ hv
    rw [val_five] at hp he
    obtain ⟨a, rfl⟩ : ∃ a, p = 6 * a + 5 := ⟨p / 6, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, e = 6 * b + 5 := ⟨e / 6, by omega⟩
    -- so m = 6(a+1)(b+1) − (a+1) − (b+1), the second form.
    refine ⟨a + 1, b + 1, by omega, by omega, Or.inr (Or.inl ?_)⟩
    push_cast at hz ⊢
    apply six_cancel
    linear_combination (-1 : Int) * hz

/-- **Step.**

A composite `6m - 1` puts `m` in the third form. -/
private theorem minus_composite (m : Nat) (hm : 1 ≤ m) (h : ¬ (6 * m - 1).Prime) :
    in_forms m := by
  -- Split 6m − 1 into two factors p and e, each at least 2.
  obtain ⟨p, e, hpe, hp2, he2⟩ := split_composite (6 * m - 1) (by omega) h
  -- Their positions on the cycle of 6 multiply to 5.
  have hres : (p : ZMod 6) * (e : ZMod 6) = 5 := by
    rw [← Nat.cast_mul, ← hpe]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show 6 * (k + 1) - 1 = 6 * k + 5 by omega]
    push_cast
    rw [show (6 : ZMod 6) = 0 by decide]
    ring
  -- And p × e = 6m − 1 as whole numbers with signs.
  have hz : (p : Int) * (e : Int) = 6 * m - 1 := by
    have h1 : ((p * e : Nat) : Int) = ((6 * m - 1 : Nat) : Int) := by rw [hpe]
    rw [Nat.cast_sub (by omega : 1 ≤ 6 * m)] at h1
    push_cast at h1
    exact h1
  -- Two cases.
  rcases res_five _ _ hres with ⟨hu, hv⟩ | ⟨hu, hv⟩
  -- p leaves 1 and e leaves 5: p = 6a + 1, e = 6b + 5,
  · have hp := mod_of_res p _ hu
    have he := mod_of_res e _ hv
    rw [val_one] at hp
    rw [val_five] at he
    obtain ⟨a, rfl⟩ : ∃ a, p = 6 * a + 1 := ⟨p / 6, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, e = 6 * b + 5 := ⟨e / 6, by omega⟩
    -- so m fits the third form with x = b + 1, y = a.
    refine ⟨b + 1, a, by omega, by omega, Or.inr (Or.inr ?_)⟩
    push_cast at hz ⊢
    apply six_cancel
    linear_combination (-1 : Int) * hz
  -- p leaves 5 and e leaves 1: p = 6a + 5, e = 6b + 1,
  · have hp := mod_of_res p _ hu
    have he := mod_of_res e _ hv
    rw [val_five] at hp
    rw [val_one] at he
    obtain ⟨a, rfl⟩ : ∃ a, p = 6 * a + 5 := ⟨p / 6, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, e = 6 * b + 1 := ⟨e / 6, by omega⟩
    -- so m fits the third form with x = a + 1, y = b.
    refine ⟨a + 1, b, by omega, by omega, Or.inr (Or.inr ?_)⟩
    push_cast at hz ⊢
    apply six_cancel
    linear_combination (-1 : Int) * hz

/-- The claim `twin_index_iff`. -/
theorem twin_index_iff_holds : twin_index_iff := by
  intro m hm
  -- Two directions.
  constructor
  -- If both are prime, m cannot be in a form: each form makes one of them a product.
  · rintro ⟨h1, h2⟩ ⟨x, y, hx, hy, h | h | h⟩
    -- First form: 6m + 1 = (6x + 1)(6y + 1), not prime.
    · have hN : 6 * m + 1 = (6 * x + 1) * (6 * y + 1) := by
        have : ((6 * m + 1 : Nat) : Int) = (((6 * x + 1) * (6 * y + 1) : Nat) : Int) := by
          push_cast
          linear_combination 6 * h
        exact_mod_cast this
      rw [hN] at h2
      exact Nat.not_prime_mul (by omega) (by omega) h2
    -- Second form: 6m + 1 = (6x − 1)(6y − 1), not prime.
    · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have hN : 6 * m + 1 = (6 * x' + 5) * (6 * y' + 5) := by
        have : ((6 * m + 1 : Nat) : Int) = (((6 * x' + 5) * (6 * y' + 5) : Nat) : Int) := by
          push_cast at h ⊢
          linear_combination 6 * h
        exact_mod_cast this
      rw [hN] at h2
      exact Nat.not_prime_mul (by omega) (by omega) h2
    -- Third form: 6m − 1 = (6x − 1)(6y + 1), not prime.
    · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
      have hN : 6 * m - 1 = (6 * x' + 5) * (6 * y + 1) := by
        zify [show 1 ≤ 6 * m by omega]
        push_cast at h ⊢
        linear_combination 6 * h
      rw [hN] at h1
      exact Nat.not_prime_mul (by omega) (by omega) h1
  -- Conversely, if m is in no form, both are prime:
  · intro hno
    by_contra hcon
    -- if one were composite, the step lemmas would put m in a form.
    rcases not_and_or.mp hcon with h | h
    · exact hno (minus_composite m hm h)
    · exact hno (plus_composite m hm h)

/-- The claim `twin_conjecture_iff` (Balestrieri). -/
theorem twin_conjecture_iff_holds : twin_conjecture_iff := by
  -- Two directions.
  constructor
  -- Infinitely many twin primes give free positions past any N:
  · intro htpc N
    -- take a twin pair p, p + 2 with p beyond 6N + 5.
    obtain ⟨p, hpN, hp, hp2⟩ := htpc (6 * N + 5)
    -- p is odd,
    have h2 : p % 2 = 1 := by
      by_contra hc
      have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
    -- and leaves 2 on division by 3 (p and p + 2 are not multiples of 3),
    have h3 : p % 3 = 2 := by
      by_contra hc
      have hc' : p % 3 = 0 ∨ p % 3 = 1 := by omega
      rcases hc' with h0 | h1
      · have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
      · have hd : 3 ∣ p + 2 := Nat.dvd_of_mod_eq_zero (by omega)
        rcases hp2.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    -- so p = 6m − 1 with m = p/6 + 1, past N,
    refine ⟨p / 6 + 1, by omega, by omega, ?_⟩
    have hm1 : 6 * (p / 6 + 1) - 1 = p := by omega
    have hm2 : 6 * (p / 6 + 1) + 1 = p + 2 := by omega
    -- and m is free because 6m − 1 and 6m + 1 are both prime.
    apply (twin_index_iff_holds (p / 6 + 1) (by omega)).mp
    rw [hm1, hm2]
    exact ⟨hp, hp2⟩
  -- Free positions past every N give twin primes past every N:
  · intro hfree N
    obtain ⟨m, hmN, hm1, hno⟩ := hfree (N + 1)
    -- a free position m makes 6m − 1 and 6m + 1 both prime,
    obtain ⟨hpa, hpb⟩ := (twin_index_iff_holds m hm1).mpr hno
    -- and 6m − 1 is past N.
    refine ⟨6 * m - 1, by omega, hpa, ?_⟩
    rw [show 6 * m - 1 + 2 = 6 * m + 1 by omega]
    exact hpb

end RNS.TwinIndexForms

#print axioms RNS.TwinIndexForms.balanced_product_holds
#print axioms RNS.TwinIndexForms.twin_index_iff_holds
#print axioms RNS.TwinIndexForms.twin_conjecture_iff_holds
