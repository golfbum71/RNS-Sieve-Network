/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.BigOperators.Associated -- `Finset.prod_primes_dvd`
import Mathlib.Algebra.BigOperators.Ring.Finset -- `Finset.prod_add`, `Finset.prod_neg`
import Mathlib.Data.Nat.Factorization.Basic     -- `Nat.Ioc_filter_dvd_card_eq_div`
import Mathlib.Data.Nat.Prime.Basic             -- `Nat.Prime.prime`
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import RNSNetwork.Nodes.Sawtooth.Conclusions

/-!
# Proofs for Sawtooth

Imports claims only, never other nodes' proofs. Proves all three of the
node's claims directly; none rests on another node.

The route: a number survives the wheels exactly when, for every wheel, it is
not a multiple of that wheel. Written as a product over the wheels of
"one minus (is a multiple)", and multiplied out, this becomes a signed sum
over choices of wheels of "is a multiple of every chosen wheel", which for
distinct primes is "is a multiple of their product". Adding up over the
numbers from 1 to the bound and swapping the two sums gives Legendre's count,
because the multiples of a number up to the bound number the bound divided by
it. At a fraction of the cycle, each rounded-down quotient is a whole part,
and whole part = (value minus remainder) / denominator turns the count into
the proportional share minus the signed sum of remainders.
-/

namespace RNS.Sawtooth

/-- **Routine.**

For distinct primes, being a multiple of every one of them is the same as
being a multiple of their product. -/
private theorem prod_dvd_iff {S : Finset Nat} (hS : ∀ q ∈ S, q.Prime) (n : Nat) :
    S.prod id ∣ n ↔ ∀ q ∈ S, q ∣ n := by
  -- Two directions.
  constructor
  -- If the product divides n, each wheel (a factor of the product) divides n.
  · intro h q hq
    exact (Finset.dvd_prod_of_mem id hq).trans h
  -- If each prime divides n, so does their product (they share no factors).
  · intro h
    exact Finset.prod_primes_dvd n (fun a ha => (hS a ha).prime) h

/-- **Key.**

Surviving every wheel, as a number (1 or 0), multiplied out over the
choices of wheels. -/
private theorem survives_expand (W : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (n : Nat) :
    (if ∀ q ∈ W, ¬ q ∣ n then (1 : Int) else 0)
      = ∑ S ∈ W.powerset, (-1 : Int) ^ S.card * (if S.prod id ∣ n then 1 else 0) := by
  -- Write "survives every wheel" as a product over the wheels of (1 if the wheel does not divide n,
  -- else 0).
  rw [← Finset.prod_boole (s := W) (p := fun q => ¬ q ∣ n) (M₀ := Int)]
  -- Each factor is 1 − (1 if the wheel divides n, else 0).
  have h1 : ∀ q ∈ W, (if ¬ q ∣ n then (1 : Int) else 0) = -(if q ∣ n then 1 else 0) + 1 := by
    intro q _
    split_ifs <;> simp_all
  -- Multiply out the product of the (−d + 1) factors: one term for each choice of wheels.
  rw [Finset.prod_congr rfl h1, Finset.prod_add]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  -- The chosen wheels are primes.
  have hS' : ∀ q ∈ S, q.Prime := fun q hq => hW q (Finset.mem_powerset.mp hS hq)
  -- Each term is (−1)^(number chosen) times the product of their divides-indicators,
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]
  congr 1
  -- which is 1 exactly when their product divides n.
  simp only [prod_dvd_iff hS' n]

/-- **Routine.**

The multiples of a number from 1 to a bound number the bound divided by
it, rounded down. -/
private theorem multiples_card (x d : Nat) :
    ((Finset.Icc 1 x).filter (fun k => d ∣ k)).card = x / d := by
  -- 1 to x is the same as "above 0 up to x".
  have h : Finset.Icc 1 x = Finset.Ioc 0 x := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [h]
  -- Mathlib counts the multiples of d there.
  exact Nat.Ioc_filter_dvd_card_eq_div x d

/-- **Routine.**

Dividing the cycle by the product of some of its wheels leaves the product
of the others. -/
private theorem complement_prod (W S : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (hS : S ⊆ W) :
    W.prod id / S.prod id = (W \ S).prod id := by
  -- The product of the chosen wheels is positive.
  have hpos : 0 < S.prod id :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hW q (hS hq)).ne_zero)
  -- The whole product is (product of the others) × (product of the chosen).
  rw [← Finset.prod_sdiff hS]
  exact Nat.mul_div_cancel _ hpos

/-- **Routine.**

Rounding down twice: `a` `k`-ths of the cycle, rounded down, then divided
by the product of some wheels and rounded down, is `a` times the product of
the other wheels, divided by `k` and rounded down. -/
private theorem floor_step (W S : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (hS : S ⊆ W)
    (k a : Nat) :
    a * W.prod id / k / S.prod id = a * (W \ S).prod id / k := by
  -- The product of the chosen wheels is positive.
  have hpos : 0 < S.prod id :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hW q (hS hq)).ne_zero)
  -- Dividing twice is dividing by the product; cancel the chosen wheels against the whole cycle.
  rw [Nat.div_div_eq_div_mul, ← Finset.prod_sdiff hS, ← mul_assoc]
  exact Nat.mul_div_mul_right _ _ hpos

/-- **Legendre's count**, proved. -/
theorem legendre_count_holds : legendre_count := by
  -- Take the wheels and the bound.
  intro W x hW
  -- The survivors are the numbers from 1 to x that survive every wheel.
  unfold survivors_upto
  -- Count them as a sum of 1s and 0s.
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  -- Expand each 1-or-0 into the alternating sum (key lemma).
  simp_rw [survives_expand W hW]
  -- Swap the two sums: choices of wheels outside, numbers inside.
  rw [Finset.sum_comm]
  -- For each choice of wheels,
  refine Finset.sum_congr rfl (fun S _ => ?_)
  -- pull out the sign,
  rw [← Finset.mul_sum]
  congr 1
  -- and the inner sum counts the multiples of the product up to x: x divided by the product.
  rw [← multiples_card x (S.prod id), Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- **The sawtooth identity**, proved. -/
theorem sawtooth_identity_holds : sawtooth_identity := by
  -- Take the wheels, the denominator k and the numerator a.
  intro W k a hW
  -- Write both counts with Legendre's formula and combine into one alternating sum.
  rw [legendre_count_holds W _ hW, legendre_count_holds W _ hW, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  -- Compare term by term.
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hSW := Finset.mem_powerset.mp hS
  -- For each choice: (a k-ths of the cycle) / (chosen product) = a × (other product) / k, and the
  -- cycle / (chosen product) = (other product).
  rw [floor_step W S hW hSW, complement_prod W S hW hSW]
  -- a × (other product) = k × (quotient) + (remainder).
  have h := Nat.div_add_mod (a * (W \ S).prod id) k
  have h2 : (k : Int) * ((a * (W \ S).prod id / k : Nat) : Int)
      + ((a * (W \ S).prod id % k : Nat) : Int) = (a : Int) * ((W \ S).prod id : Nat) := by
    exact_mod_cast h
  -- So k × quotient − a × (other product) = − remainder, with the sign attached.
  linear_combination (-1 : Int) ^ S.card * h2

/-- **An even split, read off the remainders**, proved. -/
theorem even_split_iff_remainders_cancel_holds : even_split_iff_remainders_cancel := by
  -- Take the wheels and the fraction.
  intro W k a hW
  -- The sawtooth identity at this fraction.
  have h := sawtooth_identity_holds W k a hW
  -- Two directions.
  constructor
  -- An even split makes the left side 0, so the sum of remainders is 0.
  · intro he
    have he' : (k : Int) * (survivors_upto W (a * W.prod id / k)).card
        = (a : Int) * (survivors_upto W (W.prod id)).card := by
      exact_mod_cast he
    linarith
  -- A zero sum of remainders makes the left side 0, which is an even split.
  · intro hz
    have he' : (k : Int) * (survivors_upto W (a * W.prod id / k)).card
        = (a : Int) * (survivors_upto W (W.prod id)).card := by
      linarith
    exact_mod_cast he'

end RNS.Sawtooth

#print axioms RNS.Sawtooth.legendre_count_holds
#print axioms RNS.Sawtooth.sawtooth_identity_holds
#print axioms RNS.Sawtooth.even_split_iff_remainders_cancel_holds

/-! ## Within one column -/

namespace RNS.Sawtooth

/-- **Routine.**

The multiples of a positive number `d` from 1 to `x` that land in column
`r` match one-for-one the multipliers from 1 to `x / d` that put `d`'s
multiple in column `r`. -/
private theorem column_multiples_card (x d r : Nat) (hd : 0 < d) :
    ((Finset.Icc 1 x).filter (fun n => d ∣ n ∧ n % 6 = r)).card
      = ((Finset.Icc 1 (x / d)).filter (fun m => (d * m) % 6 = r)).card := by
  -- The multiples of d in column r are exactly d times the multipliers that land in column r.
  have himg : (Finset.Icc 1 x).filter (fun n => d ∣ n ∧ n % 6 = r)
      = ((Finset.Icc 1 (x / d)).filter (fun m => (d * m) % 6 = r)).image (fun m => d * m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    -- Two directions.
    constructor
    -- A multiple d m in the range: m is at least 1 ...
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩, h3⟩
      refine ⟨m, ⟨⟨?_, ?_⟩, h3⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with h | h
        · subst h
          simp at h1
        · exact h
      -- ... and at most x / d.
      · rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
        exact h2
    -- A multiplier m in the range gives d m from 1 to x.
    · rintro ⟨m, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd h1, ?_⟩, ⟨m, rfl⟩, h3⟩
      rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm] at h2
      exact h2
  -- Multiplying by d does not merge multipliers, so the counts agree.
  rw [himg, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hd hab)]

/-- The claim `column_legendre_count`.

**Legendre's count, within one column**, proved. In a column, the wheels
2 and 3 never divide, so only the other wheels need choosing. -/
theorem column_legendre_count_holds : column_legendre_count := by
  -- Take the wheels (including 2 and 3), a column r (1 or 5) and a bound x.
  intro W r x hW h2 h3 hr
  -- The other wheels are prime.
  have hW' : ∀ q ∈ (W.erase 2).erase 3, q.Prime :=
    fun q hq => hW q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
  -- In column r, surviving every wheel is the same as surviving the other wheels:
  have hcol : ∀ n, n % 6 = r → ((∀ q ∈ W, ¬ q ∣ n) ↔ (∀ q ∈ (W.erase 2).erase 3, ¬ q ∣ n)) := by
    intro n hn
    constructor
    -- one direction is immediate;
    · intro h q hq
      exact h q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
    -- for the other, 2 and 3 never divide a number in column 1 or 5.
    · intro h q hq hd
      by_cases q2 : q = 2
      · subst q2
        omega
      · by_cases q3 : q = 3
        · subst q3
          omega
        · exact h q (Finset.mem_erase.mpr ⟨q3, Finset.mem_erase.mpr ⟨q2, hq⟩⟩) hd
  -- So the column survivors are the numbers from 1 to x in column r that survive the other wheels.
  have hset : column_survivors_upto W r x
      = (Finset.Icc 1 x).filter (fun n => n % 6 = r ∧ ∀ q ∈ (W.erase 2).erase 3, ¬ q ∣ n) := by
    ext n
    simp only [column_survivors_upto, survivors_upto, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, hs⟩, hr'⟩
      exact ⟨hn, hr', (hcol n hr').mp hs⟩
    · rintro ⟨hn, hr', hs⟩
      exact ⟨⟨hn, (hcol n hr').mpr hs⟩, hr'⟩
  -- Expand "in column r and survives the other wheels" into an alternating sum.
  have hexp : ∀ n, (if n % 6 = r ∧ ∀ q ∈ (W.erase 2).erase 3, ¬ q ∣ n then (1 : Int) else 0)
      = ∑ S ∈ ((W.erase 2).erase 3).powerset,
          (-1 : Int) ^ S.card * (if S.prod id ∣ n ∧ n % 6 = r then 1 else 0) := by
    intro n
    -- If the number is in column r, use the key lemma for the other wheels;
    by_cases hn : n % 6 = r
    · simp only [hn, true_and, and_true]
      exact survives_expand _ hW' n
    -- otherwise both sides are 0.
    · simp [hn]
  -- Count the column survivors as a sum of 1s and 0s, expand, and swap the sums.
  rw [hset, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  -- For each choice of the other wheels:
  refine Finset.sum_congr rfl (fun S hS => ?_)
  -- their product is positive;
  have hpos : 0 < S.prod id :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq =>
      (hW' q (Finset.mem_powerset.mp hS hq)).ne_zero)
  -- pull out the sign,
  rw [← Finset.mul_sum]
  congr 1
  -- and count the multiples in column r with the lemma above.
  rw [← column_multiples_card x (S.prod id) r hpos, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end RNS.Sawtooth

#print axioms RNS.Sawtooth.column_legendre_count_holds
