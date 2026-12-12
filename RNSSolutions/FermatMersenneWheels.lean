/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import RNSNetwork.Nodes.FermatMersenneWheels.Conclusions

/-!
# Proofs for FermatMersenneWheels

Imports claims only; this node rests on no other node.

Columns and index steps are induction and algebra. One chance per wheel:
distinct Fermat numbers share no factor (Mathlib's
`Nat.coprime_fermatNumber_fermatNumber`, Goldbach), and
`gcd(2^p - 1, 2^p' - 1) = 2^gcd(p, p') - 1` (Mathlib's
`Nat.pow_sub_one_gcd_pow_sub_one`). The Fermat wheel form is Mathlib's
`Nat.fermat_primeFactors_one_lt`. The Mersenne wheel form: 2 has order `p` on
wheel `q`, and that order divides `q - 1`. The Euler–Lagrange block: wheel
`2p + 1` leaves 7 on division by 8, so 2 is a square on it, and Euler's
criterion gives `2^p = 1` there.
-/

namespace RNS.FermatMersenneWheels

/-- **Routine.** 2^(2^j) leaves 4 on division by 6 for j from 1 on. -/
private theorem two_pow_two_pow_mod (j : Nat) (hj : 1 ≤ j) : 2 ^ (2 ^ j) % 6 = 4 := by
  -- Build up j from 1.
  induction j, hj using Nat.le_induction with
  -- j = 1: 2² = 4.
  | base => norm_num
  -- From j to j + 1: 2^(2^(j+1)) is the square of 2^(2^j), and 4 × 4 = 16 leaves 4.
  | succ j hj ih =>
    have h : 2 ^ (2 ^ (j + 1)) = (2 ^ (2 ^ j)) ^ 2 := by rw [← pow_mul, ← pow_succ]
    rw [h, Nat.pow_mod, ih]
    all_goals norm_num

/-- The claim `fermat_column`. -/
theorem fermat_column_holds : fermat_column := by
  intro j hj
  -- 2^(2^j) leaves 4,
  have h := two_pow_two_pow_mod j hj
  -- so the Fermat number 2^(2^j) + 1 leaves 5.
  rw [Nat.fermatNumber]
  omega

/-- The claim `fermat_index_step`. -/
theorem fermat_index_step_holds : fermat_index_step := by
  -- Take j and n with 2^(2^j) + 2 = 6n.
  intro j n h
  -- The next power is the square of this one.
  have h2 : (2 : Int) ^ (2 ^ (j + 1)) = ((2 : Int) ^ (2 ^ j)) ^ 2 := by
    rw [← pow_mul, ← pow_succ]
  -- 2^(2^j) = 6n − 2,
  have h' : (2 : Int) ^ (2 ^ j) = 6 * n - 2 := by linarith
  -- and (6n − 2)² + 2 = 6(6n² − 4n + 1).
  rw [h2, h']
  ring

/-- **Routine.** 2 to an odd power leaves 2 on division by 6. -/
private theorem two_pow_odd_mod (k : Nat) : 2 ^ (2 * k + 1) % 6 = 2 := by
  -- Build up k.
  induction k with
  -- k = 0: 2¹ = 2.
  | zero => norm_num
  -- From k to k + 1: multiply by 4, and 4 × 2 = 8 leaves 2.
  | succ k ih =>
    have h : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
    rw [h]
    omega

/-- The claim `mersenne_column`. -/
theorem mersenne_column_holds : mersenne_column := by
  intro k
  -- 2^(2k+1) leaves 2 and is at least 1,
  have h := two_pow_odd_mod k
  -- so subtracting 1 leaves 1.
  have h1 : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
  omega

/-- The claim `mersenne_index_step`. -/
theorem mersenne_index_step_holds : mersenne_index_step := by
  intro k n h
  -- 2^(2k+3) = 4 × 2^(2k+1) = 4(6n + 2) = 6(4n + 1) + 2.
  have h4 : 2 ^ (2 * k + 3) = 4 * 2 ^ (2 * k + 1) := by ring
  rw [h4, h]
  ring

/-- The claim `fermat_one_wheel`. -/
theorem fermat_one_wheel_holds : fermat_one_wheel := by
  -- Take a prime dividing the i-th and the j-th Fermat numbers.
  intro q hq i j hi hj
  -- Suppose i ≠ j.
  by_contra hne
  -- Different Fermat numbers share no factor (Mathlib),
  have hc : Nat.gcd (Nat.fermatNumber i) (Nat.fermatNumber j) = 1 :=
    Nat.coprime_fermatNumber_fermatNumber hne
  -- so the prime divides their common factor, 1,
  have hd : q ∣ Nat.gcd (Nat.fermatNumber i) (Nat.fermatNumber j) := Nat.dvd_gcd hi hj
  rw [hc] at hd
  -- which is impossible for a prime.
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

/-- The claim `mersenne_one_wheel`. -/
theorem mersenne_one_wheel_holds : mersenne_one_wheel := by
  -- Take a prime dividing 2^p − 1 and 2^p' − 1, with p and p' prime.
  intro q hq p p' hp hp' h1 h2
  -- Suppose p ≠ p'.
  by_contra hne
  -- The prime divides their common factor,
  have hd : q ∣ Nat.gcd (2 ^ p - 1) (2 ^ p' - 1) := Nat.dvd_gcd h1 h2
  -- which is 2^(gcd(p, p')) − 1,
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hd
  -- and gcd(p, p') = 1 for different primes,
  have hg : Nat.gcd p p' = 1 := (Nat.coprime_primes hp hp').mpr hne
  -- so the common factor is 2¹ − 1 = 1,
  rw [hg, show (2 : Nat) ^ 1 - 1 = 1 by norm_num] at hd
  -- which no prime divides.
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

/-- The claim `fermat_wheel_form`: Mathlib's theorem (Euler and Lucas). -/
theorem fermat_wheel_form_holds : fermat_wheel_form := by
  intro j q hj hq hd
  exact Nat.fermat_primeFactors_one_lt j q hj hq hd

/-- The claim `mersenne_wheel_form` (Fermat). -/
theorem mersenne_wheel_form_holds : mersenne_wheel_form := by
  -- Take an odd prime p and a prime q dividing 2^p − 1.
  intro p q hp hp2 hq hd
  -- 2^p is at least 1.
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  -- q is not 2: 2^p − 1 is odd.
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hd
    obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    rw [pow_succ] at hc
    omega
  -- Positions on q form a field.
  haveI := Fact.mk hp
  haveI := Fact.mk hq
  -- 2 is not 0 on q (q is a prime other than 2).
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    rcases Nat.prime_two.eq_one_or_self_of_dvd q hd2 with h' | h'
    · exact hq.one_lt.ne' h'
    · exact hq2 h'
  -- 2^p = 1 on q, since q divides 2^p − 1.
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : Nat) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    rw [Nat.cast_sub h1] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  -- 2 is not 1 on q.
  have hne1 : (2 : ZMod q) ≠ 1 := by
    intro h
    have h10 : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero h10
  -- So the order of 2 on q is exactly p (p is prime and 2 ≠ 1).
  have hord : orderOf (2 : ZMod q) = p := orderOf_eq_prime hpow hne1
  -- An order divides q − 1 (Fermat's little theorem),
  have hdvd : p ∣ q - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one h2ne
  -- q is odd,
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  -- so 2 divides q − 1 too.
  have h2dvd : 2 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  -- 2 and p share no factor (p is odd),
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  -- so 2p divides q − 1.
  obtain ⟨c, hc⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2dvd hdvd
  -- So q = 1 + 2p × c,
  have hq' : q = 1 + 2 * p * c := by
    have := hq.two_le
    omega
  -- which leaves 1 on division by 2p.
  rw [hq', Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by have := hp.two_le; omega)

/-- The claim `euler_lagrange_block` (Euler, Lagrange). -/
theorem euler_lagrange_block_holds : euler_lagrange_block := by
  -- Take a prime p leaving 3 on division by 4, with q = 2p + 1 prime.
  intro p hp h4 hq
  -- Positions on q form a field.
  haveI := Fact.mk hq
  -- q is not 2.
  have hq2 : 2 * p + 1 ≠ 2 := by omega
  -- q leaves 7 on division by 8 (p leaves 3 on division by 4).
  have h8 : (2 * p + 1) % 8 = 7 := by omega
  -- So 2 is a square on q (the supplementary law of quadratic reciprocity).
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h8)
  -- 2 is not 0 on q.
  have h2ne : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have hd : (2 * p + 1) ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 (2 * p + 1)).mp (by exact_mod_cast h)
    have hle := Nat.le_of_dvd (by norm_num) hd
    have := hp.two_le
    omega
  -- Euler's criterion: a nonzero square raised to (q − 1)/2 is 1.
  have hpow : (2 : ZMod (2 * p + 1)) ^ ((2 * p + 1) / 2) = 1 :=
    (ZMod.euler_criterion (2 * p + 1) h2ne).mp hsq
  -- (q − 1)/2 = p.
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
  -- So q divides 2^p − 1: on q, 2^p − 1 = 1 − 1 = 0.
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rw [hpow, sub_self]

end RNS.FermatMersenneWheels

#print axioms RNS.FermatMersenneWheels.fermat_column_holds
#print axioms RNS.FermatMersenneWheels.fermat_index_step_holds
#print axioms RNS.FermatMersenneWheels.mersenne_column_holds
#print axioms RNS.FermatMersenneWheels.mersenne_index_step_holds
#print axioms RNS.FermatMersenneWheels.fermat_one_wheel_holds
#print axioms RNS.FermatMersenneWheels.mersenne_one_wheel_holds
#print axioms RNS.FermatMersenneWheels.fermat_wheel_form_holds
#print axioms RNS.FermatMersenneWheels.mersenne_wheel_form_holds
#print axioms RNS.FermatMersenneWheels.euler_lagrange_block_holds
