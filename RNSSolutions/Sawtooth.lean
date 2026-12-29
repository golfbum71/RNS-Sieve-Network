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
import RNSNetwork.Nodes.BuchstabIdentity.Conclusions
import RNSSolutions.Shared.SurvivorFacts

/-!
# Proofs for Sawtooth

Imports claims only, never other nodes' proofs. The node's four claims are
steps: `legendre_count` and `column_legendre_count` from BuchstabIdentity's
`weighted_legendre` (Legendre's identity with weights: every weight 1, or
weight 1 on one column and 0 elsewhere, with factor 1), the other two from
`legendre_count`. `RNSSolutions/Assemble.lean` joins them up.

At a fraction of the cycle, each rounded-down quotient is a whole part,
and whole part = (value minus remainder) / denominator turns the count into
the proportional share minus the signed sum of remainders.
-/

namespace RNS.Sawtooth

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

/-- **Routine.** The multipliers from 1 to `x / d` whose multiple of `d` passes a test, as a count:
the shape `weighted_legendre` gives with weights 1 or 0. -/
private theorem sum_ite_eq_card {d x : Nat} (C : Nat → Prop) [DecidablePred C] :
    ∑ m ∈ Finset.Icc 1 x, (if C (d * m) then (1 : ℤ) else 0)
      = (((Finset.Icc 1 x).filter (fun m => C (d * m))).card : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- **Legendre's count**, as a step from BuchstabIdentity's `weighted_legendre` with every weight 1
and factor 1. -/
theorem legendre_count_step (hL : RNS.BuchstabIdentity.weighted_legendre) : legendre_count := by
  intro W x hW
  have h := hL ℤ (fun _ => 1) W 1 x hW
  simp only [RNS.BuchstabIdentity.weighted_survivors, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, smul_eq_mul, mul_one, nsmul_eq_mul] at h
  exact h

/-- **The sawtooth identity**, as a step from `legendre_count`. -/
theorem sawtooth_identity_step (hL : legendre_count) : sawtooth_identity := by
  -- Take the wheels, the denominator k and the numerator a.
  intro W k a hW
  -- Write both counts with Legendre's formula and combine into one alternating sum.
  rw [hL W _ hW, hL W _ hW, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  -- Compare term by term.
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hSW := Finset.mem_powerset.mp hS
  -- For each choice: (a k-ths of the cycle) / (chosen product) = a × (other product) / k, and the
  -- cycle / (chosen product) = (other product).
  rw [floor_step W S hW hSW, RNS.SurvivorFacts.complement_prod W S hW hSW]
  -- a × (other product) = k × (quotient) + (remainder).
  have h := Nat.div_add_mod (a * (W \ S).prod id) k
  have h2 : (k : Int) * ((a * (W \ S).prod id / k : Nat) : Int)
      + ((a * (W \ S).prod id % k : Nat) : Int) = (a : Int) * ((W \ S).prod id : Nat) := by
    exact_mod_cast h
  -- So k × quotient − a × (other product) = − remainder, with the sign attached.
  linear_combination (-1 : Int) ^ S.card * h2

/-- **An even split, read off the remainders**, as a step from `sawtooth_identity`. -/
theorem even_split_iff_remainders_cancel_step (hS : sawtooth_identity) :
    even_split_iff_remainders_cancel := by
  -- Take the wheels and the fraction.
  intro W k a hW
  -- The sawtooth identity at this fraction.
  have h := hS W k a hW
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

#print axioms RNS.Sawtooth.legendre_count_step
#print axioms RNS.Sawtooth.sawtooth_identity_step
#print axioms RNS.Sawtooth.even_split_iff_remainders_cancel_step

/-! ## Within one column -/

namespace RNS.Sawtooth

/-- The claim `column_legendre_count`, as a step from BuchstabIdentity's `weighted_legendre`: the
other wheels, with weight 1 on column `r` and 0 elsewhere. In a column, the wheels 2 and 3 never
divide, so only the other wheels need choosing. -/
theorem column_legendre_count_step (hL : RNS.BuchstabIdentity.weighted_legendre) :
    column_legendre_count := by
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
  -- So the column survivors are the survivors of the other wheels in column r,
  have hset : column_survivors_upto W r x
      = (survivors_upto ((W.erase 2).erase 3) x).filter (fun n => n % 6 = r) := by
    ext n
    simp only [column_survivors_upto, survivors_upto, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hn, hs⟩, hr'⟩
      exact ⟨⟨hn, (hcol n hr').mp hs⟩, hr'⟩
    · rintro ⟨⟨hn, hs⟩, hr'⟩
      exact ⟨⟨hn, (hcol n hr').mpr hs⟩, hr'⟩
  -- counted by Legendre's identity with weight 1 on column r and 0 elsewhere.
  have h := hL ℤ (fun n => if n % 6 = r then 1 else 0) ((W.erase 2).erase 3) 1 x hW'
  simp only [RNS.BuchstabIdentity.weighted_survivors, one_mul, zsmul_eq_mul] at h
  rw [hset, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [h]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [sum_ite_eq_card (fun n => n % 6 = r)]
  push_cast
  ring

end RNS.Sawtooth

#print axioms RNS.Sawtooth.column_legendre_count_step
