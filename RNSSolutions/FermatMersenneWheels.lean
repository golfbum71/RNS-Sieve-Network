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

private theorem two_pow_two_pow_mod (j : Nat) (hj : 1 ≤ j) : 2 ^ (2 ^ j) % 6 = 4 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h : 2 ^ (2 ^ (j + 1)) = (2 ^ (2 ^ j)) ^ 2 := by rw [← pow_mul, ← pow_succ]
    rw [h, Nat.pow_mod, ih]
    all_goals norm_num

theorem fermat_column_holds : fermat_column := by
  intro j hj
  have h := two_pow_two_pow_mod j hj
  rw [Nat.fermatNumber]
  omega

theorem fermat_index_step_holds : fermat_index_step := by
  intro j n h
  have h2 : (2 : Int) ^ (2 ^ (j + 1)) = ((2 : Int) ^ (2 ^ j)) ^ 2 := by
    rw [← pow_mul, ← pow_succ]
  have h' : (2 : Int) ^ (2 ^ j) = 6 * n - 2 := by linarith
  rw [h2, h']
  ring

private theorem two_pow_odd_mod (k : Nat) : 2 ^ (2 * k + 1) % 6 = 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
    rw [h]
    omega

theorem mersenne_column_holds : mersenne_column := by
  intro k
  have h := two_pow_odd_mod k
  have h1 : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
  omega

theorem mersenne_index_step_holds : mersenne_index_step := by
  intro k n h
  have h4 : 2 ^ (2 * k + 3) = 4 * 2 ^ (2 * k + 1) := by ring
  rw [h4, h]
  ring

theorem fermat_one_wheel_holds : fermat_one_wheel := by
  intro q hq i j hi hj
  by_contra hne
  have hc : Nat.gcd (Nat.fermatNumber i) (Nat.fermatNumber j) = 1 :=
    Nat.coprime_fermatNumber_fermatNumber hne
  have hd : q ∣ Nat.gcd (Nat.fermatNumber i) (Nat.fermatNumber j) := Nat.dvd_gcd hi hj
  rw [hc] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

theorem mersenne_one_wheel_holds : mersenne_one_wheel := by
  intro q hq p p' hp hp' h1 h2
  by_contra hne
  have hd : q ∣ Nat.gcd (2 ^ p - 1) (2 ^ p' - 1) := Nat.dvd_gcd h1 h2
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hd
  have hg : Nat.gcd p p' = 1 := (Nat.coprime_primes hp hp').mpr hne
  rw [hg, show (2 : Nat) ^ 1 - 1 = 1 by norm_num] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

theorem fermat_wheel_form_holds : fermat_wheel_form := by
  intro j q hj hq hd
  exact Nat.fermat_primeFactors_one_lt j q hj hq hd

theorem mersenne_wheel_form_holds : mersenne_wheel_form := by
  intro p q hp hp2 hq hd
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hd
    obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    rw [pow_succ] at hc
    omega
  haveI := Fact.mk hp
  haveI := Fact.mk hq
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
    rcases Nat.prime_two.eq_one_or_self_of_dvd q hd2 with h' | h'
    · exact hq.one_lt.ne' h'
    · exact hq2 h'
  have hpow : (2 : ZMod q) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : Nat) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    rw [Nat.cast_sub h1] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hne1 : (2 : ZMod q) ≠ 1 := by
    intro h
    have h10 : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero h10
  have hord : orderOf (2 : ZMod q) = p := orderOf_eq_prime hpow hne1
  have hdvd : p ∣ q - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one h2ne
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  have h2dvd : 2 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  obtain ⟨c, hc⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2dvd hdvd
  have hq' : q = 1 + 2 * p * c := by
    have := hq.two_le
    omega
  rw [hq', Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by have := hp.two_le; omega)

theorem euler_lagrange_block_holds : euler_lagrange_block := by
  intro p hp h4 hq
  haveI := Fact.mk hq
  have hq2 : 2 * p + 1 ≠ 2 := by omega
  have h8 : (2 * p + 1) % 8 = 7 := by omega
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) :=
    (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h8)
  have h2ne : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have hd : (2 * p + 1) ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 (2 * p + 1)).mp (by exact_mod_cast h)
    have hle := Nat.le_of_dvd (by norm_num) hd
    have := hp.two_le
    omega
  have hpow : (2 : ZMod (2 * p + 1)) ^ ((2 * p + 1) / 2) = 1 :=
    (ZMod.euler_criterion (2 * p + 1) h2ne).mp hsq
  rw [show (2 * p + 1) / 2 = p by omega] at hpow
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
