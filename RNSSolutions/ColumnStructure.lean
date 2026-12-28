/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.Field.ZMod        -- remainders modulo a prime form a field
import Mathlib.Data.Nat.Factors          -- `Nat.primeFactorsList`
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime      -- `norm_num` proving small numbers not prime
import Mathlib.Tactic.Push               -- `push Not`
import RNSNetwork.Nodes.Wheel6.Conclusions
import RNSNetwork.Nodes.ColumnStructure.Conclusions

/-!
# Proofs for ColumnStructure

Imports claims only. The two prime-factor conclusions are proved as steps from
`Wheel6.prime_gt_three_is_candidate`, taken as the hypothesis `h_w6`.

Tactic proofs are copied from `rns_sieve_6.lean` (Part C and the column
lemmas), with each call to `prime_gt_three_is_candidate` replaced by `h_w6`.
-/

namespace RNS.ColumnStructure

/-- The claim `columns_multiply`: four products, each written out. -/
theorem columns_multiply_holds : columns_multiply := by
  unfold columns_multiply
  -- Take positions a and b.
  intro a b
  -- Give the resulting position for each of the four products,
  refine ⟨⟨6 * a * b + 5 * a + 5 * b + 4, ?_⟩, ⟨6 * a * b + a + 5 * b, ?_⟩,
    ⟨6 * b * a + b + 5 * a, ?_⟩, ⟨6 * a * b + a + b, ?_⟩⟩ <;>
  -- and check each one by expanding (6a + 5)(6b + 5) = 6(6ab + 5a + 5b + 4) + 1 and so on.
  (simp only [col_minus, col_plus]; ring)

/-- **Routine.** 6 is not 0 on a prime wheel other than 2 and 3. -/
private theorem six_ne_zero_of_prime {p : Nat} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (6 : ZMod p) ≠ 0 := by
  intro h6
  -- Otherwise the prime divides 6, so it is at most 6; try each number from 2 to 6.
  have hdvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by exact_mod_cast h6)
  clear h6
  have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := hp.two_le
  interval_cases p
  -- 2 and 3 are excluded,
  · exact hp2 rfl
  · exact hp3 rfl
  -- 4 is not prime, 5 does not divide 6, and 6 is not prime.
  · exact absurd hp (by norm_num)
  · exact absurd hdvd (by norm_num)
  · exact absurd hp (by norm_num)

/-- The claim `col_minus_periodicity`. -/
theorem col_minus_periodicity_holds : col_minus_periodicity := by
  unfold col_minus_periodicity
  -- Take a prime other than 2 and 3.
  intro p hp hp2 hp3
  -- Its positions form a field.
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.pos.ne'⟩
  -- 6 is not 0 on this wheel, so it has an inverse c there.
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, 6 * c = 1 :=
    ⟨(6 : ZMod p)⁻¹, mul_inv_cancel₀ (six_ne_zero_of_prime hp hp2 hp3)⟩
  -- Let x = −5c, that is −5/6 on the wheel: the one position where 6n + 5 is 0.
  set x : ZMod p := -5 * c with hxdef
  -- For any n: 6n + 5 = 0 on the wheel exactly when n = x.
  have hchar : ∀ n : Nat, (6 * (n : ZMod p) + 5 = 0) ↔ (n : ZMod p) = x := by
    intro n
    rw [hxdef]
    constructor
    -- If 6n + 5 = 0, multiply by c.
    · intro h
      linear_combination c * h - (n : ZMod p) * hc
    -- If n = −5c, multiply by 6.
    · intro h
      linear_combination 6 * h - 5 * hc
  -- The answer is the position of x as a whole number below p.
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  intro n
  -- The column entry 6n + 5, seen on the wheel.
  have hcol : (col_minus n : ZMod p) = 6 * (n : ZMod p) + 5 := by
    unfold col_minus; push_cast; ring
  -- So p divides the entry exactly when n = x on the wheel.
  rw [← ZMod.natCast_eq_zero_iff (col_minus n) p, hcol, hchar n]
  -- Turn "n = x on the wheel" into "remainder of n is x's position":
  constructor
  · intro h
    -- one way, reduce n first ...
    have heq : ((n % p : ℕ) : ZMod p) = x := by
      rw [ZMod.natCast_mod n p]; exact h
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast] at hval
    rwa [Nat.mod_eq_of_lt (Nat.mod_lt n hp.pos)] at hval
  -- ... the other way, rebuild from the remainder.
  · intro h
    have heq : ((n % p : ℕ) : ZMod p) = x := by
      rw [h]; exact ZMod.natCast_rightInverse x
    rw [ZMod.natCast_mod n p] at heq
    exact heq

/-- **Routine.** A product of numbers each leaving remainder 1 on division by 6 leaves remainder 1. -/
private theorem list_prod_mod_six_of_all_one_mod_six :
    ∀ l : List Nat, (∀ p ∈ l, p % 6 = 1) → l.prod % 6 = 1 := by
  -- Build the list one number at a time.
  intro l
  induction l with
  -- An empty product is 1.
  | nil => intro _; simp
  | cons a t ih =>
      -- Adding a number with remainder 1 to a product with remainder 1 gives remainder 1 × 1 = 1.
      intro h
      have ha : a % 6 = 1 := h a (List.mem_cons.mpr (Or.inl rfl))
      have ht : ∀ p ∈ t, p % 6 = 1 := fun p hp => h p (List.mem_cons.mpr (Or.inr hp))
      rw [List.prod_cons, Nat.mul_mod, ha, ih ht]

/-- **Key.** Every 6n − 1 number has a 6n − 1 prime factor. -/
private theorem minus_factor_aux (h_w6 : RNS.Wheel6.prime_gt_three_is_candidate)
    (n : Nat) : ∃ p, p.Prime ∧ p ∣ col_minus n ∧ p % 6 = 5 := by
  -- Suppose none of its prime factors leaves remainder 5.
  by_contra hcon
  push Not at hcon
  -- The number itself leaves remainder 5 on division by 6.
  have hx_mod : col_minus n % 6 = 5 := by unfold col_minus; omega
  -- Then every prime factor leaves remainder 1:
  have hall1 : ∀ p ∈ (col_minus n).primeFactorsList, p % 6 = 1 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hpdvd : p ∣ col_minus n := Nat.dvd_of_mem_primeFactorsList hp
    have hne5 : p % 6 ≠ 5 := hcon p hprime hpdvd
    -- it is not 2 (the number is odd),
    have hne2 : p ≠ 2 := by
      intro h
      rw [h] at hpdvd
      unfold col_minus at hpdvd
      omega
    -- not 3 (the number is not a multiple of 3),
    have hne3 : p ≠ 3 := by
      intro h
      rw [h] at hpdvd
      unfold col_minus at hpdvd
      omega
    -- so it is above 3,
    have hgt3 : 3 < p := by
      have h2 := hprime.two_le
      omega
    -- so it leaves remainder 1 or 5 (Wheel6), and not 5 by assumption.
    have hcand := h_w6 p hprime hgt3
    unfold is_candidate at hcand
    simp only [Bool.or_eq_true, beq_iff_eq] at hcand
    omega
  -- So the product of its prime factors leaves remainder 1,
  have hprodmod : (col_minus n).primeFactorsList.prod % 6 = 1 :=
    list_prod_mod_six_of_all_one_mod_six _ hall1
  -- but that product is the number itself, which leaves 5. Contradiction.
  have hne0 : col_minus n ≠ 0 := by unfold col_minus; omega
  rw [Nat.prod_primeFactorsList hne0] at hprodmod
  omega

/-- **Step:** `Wheel6` implies every 6n-1 number has a 6n-1 prime factor. -/
theorem col_minus_has_minus_prime_factor_step
    (h_w6 : RNS.Wheel6.prime_gt_three_is_candidate) : col_minus_has_minus_prime_factor := by
  -- This is exactly the lemma above.
  unfold col_minus_has_minus_prime_factor
  exact minus_factor_aux h_w6

/-- **Step:** `Wheel6` implies a composite 6n-1 number has a smaller 6n-1
prime factor. -/
theorem col_minus_composite_has_proper_minus_factor_step
    (h_w6 : RNS.Wheel6.prime_gt_three_is_candidate) :
    col_minus_composite_has_proper_minus_factor := by
  unfold col_minus_composite_has_proper_minus_factor
  -- Take a composite 6n − 1 number.
  intro n hcomp
  -- It has a 6n − 1 prime factor p (lemma above).
  obtain ⟨p, hp, hpdvd, hp5⟩ := minus_factor_aux h_w6 n
  refine ⟨p, hp, hpdvd, hp5, ?_⟩
  -- p is at most the number (it divides it).
  have hle : p ≤ col_minus n := Nat.le_of_dvd (by unfold col_minus; omega) hpdvd
  -- p is strictly smaller, or equal.
  rcases lt_or_eq_of_le hle with h | h
  -- Smaller is what we want.
  · exact h
  -- Equal would make the number prime. Contradiction.
  · exfalso; exact hcomp (h ▸ hp)

end RNS.ColumnStructure

#print axioms RNS.ColumnStructure.columns_multiply_holds
#print axioms RNS.ColumnStructure.col_minus_periodicity_holds
#print axioms RNS.ColumnStructure.col_minus_has_minus_prime_factor_step
#print axioms RNS.ColumnStructure.col_minus_composite_has_proper_minus_factor_step
