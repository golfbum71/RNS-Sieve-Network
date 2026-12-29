/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BonseCeiling.Conclusions
import RNSSolutions.Shared.WheelFacts
import Mathlib.NumberTheory.Bertrand   -- `Nat.exists_prime_lt_and_le_two_mul`; brings in the
                                       -- big-operator lemmas used below
import Mathlib.Tactic.NormNum.Prime    -- `norm_num` proving small numbers prime
import Mathlib.Tactic.Linarith

/-!
# Proofs for BonseCeiling

Imports claims only, never other nodes' proofs. Rests on no other node.

Idea (the classical proof, by strong induction over the primes). For a prime
`p` from 11 on, Bertrand's postulate gives a prime `q` with `p/2 < q < p`.
The wheels below `p` include `q` and every wheel below `q`, so the cycle for
`p` is at least `q` times the cycle for `q`. If `q` is at least 11, the cycle
for `q` exceeds `q` squared by induction, so the cycle for `p` exceeds `q`
cubed, which is at least four times `q` squared, which exceeds `p` squared
because `p < 2q`. If `q` is below 11, then `p` is at most 19 and the wheels
2, 3, 5, 7 (and 11, 13 when `p` is 17 or 19) already make the cycle large
enough.
-/

namespace RNS.BonseCeiling

/-- **Routine.**

The product of any set of the wheels below `m` is at most their whole cycle (it divides it). -/
private theorem prod_le_primorial {s : Finset Nat} {m : Nat} (h : s ⊆ active_primes m) :
    s.prod id ≤ primorial_modulus m :=
  Nat.le_of_dvd (WheelFacts.primorial_modulus_pos m)
    (by rw [WheelFacts.primorial_modulus_eq]; exact Finset.prod_dvd_prod_of_subset _ _ id h)

/-- **Step.**

For a prime `q` below `p`, the cycle for `p` is at least `q` times the
cycle for `q`. -/
private theorem cycle_step {q p : Nat} (hq : q.Prime) (hqp : q < p) :
    q * primorial_modulus q ≤ primorial_modulus p := by
  -- `q` is not a wheel below itself.
  have hnot : q ∉ active_primes q := fun h =>
    (lt_irrefl q) (WheelFacts.mem_active_primes.mp h).1
  -- `q` together with the wheels below it are all wheels below `p`.
  have hsub : insert q (active_primes q) ⊆ active_primes p := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact WheelFacts.mem_active_primes.mpr ⟨hqp, hq⟩
    · have hx' := WheelFacts.mem_active_primes.mp hx
      exact WheelFacts.mem_active_primes.mpr ⟨lt_trans hx'.1 hqp, hx'.2⟩
  -- So q × (product below q) is at most the product below p.
  have hle := prod_le_primorial hsub
  rw [Finset.prod_insert hnot] at hle
  rw [WheelFacts.primorial_modulus_eq q]
  exact hle

/-- **Routine.** The product of an explicit set of primes, each below `p`, is at most the cycle for
`p`. -/
private theorem prod_le_primorial_of_lt {s : Finset Nat} {p : Nat} (hs : ∀ x ∈ s, x < p ∧ x.Prime) :
    s.prod id ≤ primorial_modulus p :=
  prod_le_primorial fun x hx => WheelFacts.mem_active_primes.mpr (hs x hx)

/-- **Step.** The primes 11, 13, 17 and 19, by counting the small wheels: below 11 and 13 the wheels
2, 3, 5, 7 give a cycle of at least 210 > 13²; below 17 and 19 the wheels up to 13 give at least
30030 > 19². -/
private theorem small_case {p : Nat} (hp : p.Prime) (h11 : 11 ≤ p) (h19 : p ≤ 19) :
    p ^ 2 < primorial_modulus p := by
  by_cases hp13 : p ≤ 13
  · have hle : ({2, 3, 5, 7} : Finset Nat).prod id ≤ primorial_modulus p :=
      prod_le_primorial_of_lt (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by norm_num⟩)
    have hsq : p ^ 2 ≤ 13 ^ 2 := Nat.pow_le_pow_left hp13 2
    have h210 : ({2, 3, 5, 7} : Finset Nat).prod id = 210 := by decide
    rw [h210] at hle
    norm_num at hsq
    omega
  · have hle : ({2, 3, 5, 7, 11, 13} : Finset Nat).prod id ≤ primorial_modulus p :=
      prod_le_primorial_of_lt (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by norm_num⟩)
    have hsq : p ^ 2 ≤ 19 ^ 2 := Nat.pow_le_pow_left h19 2
    have h30030 : ({2, 3, 5, 7, 11, 13} : Finset Nat).prod id = 30030 := by decide
    rw [h30030] at hle
    norm_num at hsq
    omega

/-- **The ceiling lies inside one combined cycle**, proved. -/
theorem ceiling_inside_cycle_holds : ceiling_inside_cycle := by
  -- Prove it for all primes p from 11 on, assuming it for every smaller prime.
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    -- Take a prime p from 11 on.
    intro hp h11
    -- p is odd.
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    -- Bertrand's postulate: there is a prime q with p/2 < q ≤ p (taking p/2 rounded down).
    obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (p / 2) (by omega)
    -- q is below p (p is odd, so q ≠ p) ...
    have hqp : q < p := by omega
    -- ... and p is below 2q.
    have hp2q : p < 2 * q := by omega
    -- The product below p is at least q × (product below q).
    have hstep := cycle_step hq hqp
    -- Two cases on q.
    by_cases hq11 : 11 ≤ q
    · -- `q` is at least 11: use the induction hypothesis at `q`.
      -- By the induction hypothesis, q² < product below q.
      have hih : q ^ 2 < primorial_modulus q := ih q hqp hq hq11
      have hq0 : 0 < q := hq.pos
      -- p² < 4q², since p < 2q.
      have a : p ^ 2 < 4 * q ^ 2 := by nlinarith [hp2q, hq0, Nat.zero_le p]
      -- 4q² ≤ q × q², since q ≥ 11 ≥ 4.
      have b : 4 * q ^ 2 ≤ q * q ^ 2 := by nlinarith [hq11, Nat.zero_le (q ^ 2)]
      -- q × q² < q × (product below q).
      have c : q * q ^ 2 < q * primorial_modulus q := by nlinarith [hih, hq0]
      -- Chain: p² < product below q × q ≤ product below p.
      linarith
    · -- `q` is below 11, so `p` is at most 19 (it is below 2q ≤ 20).
      exact small_case hp h11 (by omega)

end RNS.BonseCeiling

#print axioms RNS.BonseCeiling.ceiling_inside_cycle_holds
