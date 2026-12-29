/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Topology.Algebra.InfiniteSum.Basic -- `tprod_congr`, `HasProd.tprod_eq`
import Mathlib.Tactic.FinCases
import RNSNetwork.Nodes.SingularSeries.Conclusions
import RNSNetwork.Nodes.TwinConstant.Conclusions
import RNSSolutions.Shared.WheelFacts

/-!
# Proof for TwinConstant

Imports claims only, never other nodes' proofs. The conclusion is proved as
a step from the claim `SingularSeries.factor_multipliable`, taken as the
hypothesis `h_mult`; `RNSSolutions/Assemble.lean` plugs in the finished proof.

Tactic proof: from `twin_prime_constant_eq_classical` and its helpers in
`rns_sieve_6.lean` (Bonus section and Part B Step 3 testbed), with the call
to the product's convergence replaced by `h_mult`.

Idea: the wheel of size 2 contributes exactly the factor 2; every odd wheel
contributes exactly one minus one over (its size minus one) squared; so
splitting the product at 2 gives the classical form.
-/

namespace RNS.TwinConstant

open RNS.WheelFacts

/-- **Routine.** On a wheel above 2, the twin pattern covers 2 positions (0 and 2 are both below
it). -/
private theorem w_twin_eq_two (p : Nat) (hp2 : 2 < p) :
    w ({0, 2} : Finset Nat) p = 2 := by
  -- Both offsets are below the wheel.
  have hlt : ∀ t ∈ ({0, 2} : Finset Nat), t < p := by
    intro t ht
    fin_cases ht <;> omega
  -- The pattern has two offsets.
  have hcard : ({0, 2} : Finset Nat).card = 2 := by decide
  rw [w_eq_card_of_lt _ p hlt, hcard]

/-- **Step.** On a wheel above 2, the twin factor minus 1 is −1/(p − 1)². -/
private theorem delta_eq_twin (p : Nat) (hp2 : 2 < p) :
    singular_series_delta ({0, 2} : Finset Nat) p = -1 / ((p : Real) - 1) ^ 2 := by
  -- Two offsets, two positions covered.
  have hcard : ({0, 2} : Finset Nat).card = 2 := by decide
  have hw := w_twin_eq_two p hp2
  -- Write out the factor: (1 − 2/p) / (1 − 1/p)².
  unfold singular_series_delta singular_series_factor
  rw [hcard, hw]
  -- p is above 2, so p − 1 is not zero.
  have hpR : (2 : Real) < (p : Real) := by exact_mod_cast hp2
  have hden_ne : ((p : Real) - 1) ≠ 0 := by linarith
  -- Clear denominators; the difference from 1 is −1/(p − 1)².
  push_cast
  field_simp
  ring

/-- **Routine.** On the wheel 2 the twin factor is 2: the pattern covers one of its two positions. -/
private theorem singular_series_factor_two_eq_two :
    singular_series_factor ({0, 2} : Finset Nat) 2 = 2 := by
  -- 0 and 2 both leave remainder 0 on division by 2.
  have hw : w ({0, 2} : Finset Nat) 2 = 1 := by decide
  -- Write out the factor: (1 − 1/2) / (1 − 1/2)² = 2.
  unfold singular_series_factor
  rw [hw]
  norm_num

/-- **Step.** On an odd wheel the twin factor is the classical 1 − 1/(p − 1)². -/
private theorem singular_series_factor_odd_eq_classical (p : Nat.Primes) (hp2 : (p : ℕ) ≠ 2) :
    singular_series_factor ({0, 2} : Finset Nat) (p : ℕ)
      = 1 - 1 / (((p : ℕ) : Real) - 1) ^ 2 := by
  -- An odd prime is above 2.
  have hgt : 2 < (p : ℕ) := lt_of_le_of_ne p.2.two_le (Ne.symm hp2)
  rw [singular_series_factor_eq_one_add, delta_eq_twin (p : ℕ) hgt]
  ring

/-- **Routine.** In a convergent product, replacing one nonzero factor by 1 divides the product by
that factor: multiply by the one-point product that is the inverse of that factor at its place and
1 elsewhere. -/
private theorem hasProd_update_one {β : Type*} [DecidableEq β] (f : β → ℝ) (p₂ : β) (a : ℝ)
    (hf : HasProd f a) (hne : f p₂ ≠ 0) :
    HasProd (Function.update f p₂ 1) (a / f p₂) := by
  have h := hf.mul (hasProd_ite_eq p₂ (f p₂)⁻¹)
  -- Factor by factor, the product is the updated one.
  have hfun : (fun b => f b * (if b = p₂ then (f p₂)⁻¹ else 1)) = Function.update f p₂ 1 := by
    funext b
    by_cases hb : b = p₂
    · rw [hb, if_pos rfl, Function.update_self, mul_inv_cancel₀ hne]
    · rw [if_neg hb, mul_one, Function.update_of_ne hb]
  rwa [hfun, ← div_eq_mul_inv] at h

/-- **Routine.** In a convergent product of real numbers, leaving out one nonzero factor divides the
product by that factor. The factors left are indexed by `{x // P x}`, where `P` fails only at the
left-out index `b`. -/
private theorem hasProd_subtype_of_ne {β : Type*} [DecidableEq β] {f : β → ℝ} {a : ℝ} (b : β)
    {P : β → Prop} (hP : ∀ x, ¬ P x ↔ x = b) (hf : HasProd f a) (hne : f b ≠ 0) :
    HasProd (f ∘ (Subtype.val : {x // P x} → β)) (a / f b) := by
  -- Replace the factor at b by 1: the product is divided by f b.
  have hupd := hasProd_update_one f b a hf hne
  -- Off the subtype the replaced factors are 1, so the product over the subtype is the same.
  have hcond : ∀ x ∉ Set.range (Subtype.val : {x // P x} → β), Function.update f b 1 x = 1 := by
    intro x hx
    have hxb : x = b := (hP x).mp fun hPx => hx ⟨⟨x, hPx⟩, rfl⟩
    rw [hxb]
    exact Function.update_self b 1 f
  have hsub := (Subtype.val_injective.hasProd_iff hcond).mpr hupd
  -- On the subtype the replacement does nothing.
  have heq : Function.update f b 1 ∘ (Subtype.val : {x // P x} → β) = f ∘ Subtype.val := by
    funext q
    simp only [Function.comp_apply]
    exact Function.update_of_ne (fun h => (hP q.1).mpr h q.2) 1 f
  rwa [heq] at hsub

/-- **Step:** convergence of the correction product implies that the twin
constant equals the classical one. -/
theorem twin_prime_constant_eq_classical_step
    (h_mult : RNS.SingularSeries.factor_multipliable) :
    twin_prime_constant_eq_classical := by
  unfold twin_prime_constant_eq_classical
  -- Name the twin pattern T, its wheel factors f, and the prime 2 as p₂.
  set T : Finset Nat := ({0, 2} : Finset Nat) with hTdef
  set f : Nat.Primes → ℝ := fun p => singular_series_factor T p with hfdef
  set p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩ with hp2def
  -- T has at least one offset.
  have hk : 1 ≤ T.card := by rw [hTdef]; decide
  -- The factor at 2 is 2 ...
  have hf2 : f p₂ = 2 := by
    rw [hfdef]; exact singular_series_factor_two_eq_two
  -- ... which is not zero.
  have hf2ne : f p₂ ≠ 0 := by rw [hf2]; norm_num
  -- The full product of the factors converges to the twin constant (SingularSeries).
  have hHP : HasProd f (hardy_littlewood_constant T) := (h_mult T hk).hasProd
  -- Leaving out the factor at 2, the product over the odd primes is (twin constant) / 2.
  have hHPsub : HasProd (f ∘ (Subtype.val : {q : Nat.Primes // (q : ℕ) ≠ 2} → Nat.Primes))
      (hardy_littlewood_constant T / f p₂) :=
    hasProd_subtype_of_ne p₂ (fun x => by
      simp only [ne_eq, not_not]
      exact ⟨fun h => Subtype.ext h, fun h => by subst h; rfl⟩) hHP hf2ne
  have htprod_eq : ∏' q : {q : Nat.Primes // (q : ℕ) ≠ 2}, f q.1
      = hardy_littlewood_constant T / f p₂ := hHPsub.tprod_eq
  -- and each odd factor is the classical 1 − 1/(p − 1)².
  have hterms_eq : ∏' q : {q : Nat.Primes // (q : ℕ) ≠ 2}, f q.1
      = ∏' q : {q : Nat.Primes // (q : ℕ) ≠ 2},
          (1 - 1 / (((q : Nat.Primes) : ℕ) - 1 : Real) ^ 2) := by
    apply tprod_congr
    intro q
    rw [hfdef]
    exact singular_series_factor_odd_eq_classical q.1 q.2
  rw [hterms_eq] at htprod_eq
  -- The classical constant is 2 times that product; rearrange.
  unfold twin_prime_classical_constant
  rw [htprod_eq, hf2]
  ring

end RNS.TwinConstant

#print axioms RNS.TwinConstant.twin_prime_constant_eq_classical_step
