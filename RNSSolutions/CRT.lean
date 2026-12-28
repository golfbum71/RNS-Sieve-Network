/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.ZMod.QuotientRing          -- `ZMod.prodEquivPi` (Chinese Remainder)
import Mathlib.Algebra.Ring.Pi                 -- `Pi.evalRingHom`
import Mathlib.Data.Nat.Prime.Basic            -- `Nat.coprime_primes`
import RNSNetwork.Nodes.CRT.Conclusions

/-!
# Proof for CRT

Proves `RNS.CRT.crt_map_bijective`. The tactic proof is the one from
`crtMapBijective` in the `HardyLittlewood` repository (already compiled on
this Lean version), renamed back to the `rns_sieve_6.lean` names.

Idea: the active primes are pairwise coprime, so Mathlib's Chinese Remainder
ring isomorphism `ZMod.prodEquivPi` identifies remainders modulo their product
with tuples of remainders modulo each one; `crt_map` agrees with that
isomorphism coordinate by coordinate, so it is a bijection too.
-/

namespace RNS.CRT

/-- **Routine.** Everything in the list of active wheels is a prime. -/
private theorem mem_active_primes_is_prime (limit : Nat) (q : Nat)
    (hq : q ∈ active_primes limit) : q.Prime := by
  -- The active wheels are the primes below the limit, picked out by a filter; read off the "is
  -- prime" part.
  unfold active_primes at hq
  exact (Finset.mem_filter.mp hq).2

/-- **Routine.** Every active wheel divides the big cycle, since the big cycle is the product of all
of them. -/
private theorem active_prime_dvd_primorial_modulus (limit : Nat) (q : Nat)
    (hq : q ∈ active_primes limit) : q ∣ primorial_modulus limit := by
  unfold primorial_modulus
  exact Finset.dvd_prod_of_mem id hq

/-- The claim `crt_map_bijective` (Chinese Remainder Theorem): positions on the big cycle match one-
for-one with lists of positions, one on each wheel. -/
theorem crt_map_bijective_holds : crt_map_bijective := by
  unfold crt_map_bijective
  -- Fix the limit, so the wheels are the primes below it.
  intro limit
  -- Step 1: any two different wheels share no common factor (two different primes are coprime).
  have hcoprime :
      Pairwise (Function.onFun Nat.Coprime (fun q : active_primes limit => (q : ℕ))) := by
    intro q q' hne
    have hqp : (q : ℕ).Prime := mem_active_primes_is_prime limit q q.2
    have hqp' : (q' : ℕ).Prime := mem_active_primes_is_prime limit q' q'.2
    have hneq : (q : ℕ) ≠ (q' : ℕ) := fun h => hne (Subtype.ext h)
    exact (Nat.coprime_primes hqp hqp').mpr hneq
  -- Step 2: the product over the wheels, written as Mathlib writes it, is the big cycle.
  have hprodeq : (∏ q : active_primes limit, (q : ℕ)) = primorial_modulus limit := by
    unfold primorial_modulus
    exact Finset.prod_coe_sort (active_primes limit) id
  -- Step 3: Mathlib's Chinese Remainder Theorem gives a matching (a ring isomorphism) between the
  -- big cycle and the lists of positions on the wheels.
  have E : ZMod (primorial_modulus limit) ≃+* (∀ q : active_primes limit, ZMod (q : ℕ)) := by
    rw [← hprodeq]
    exact ZMod.prodEquivPi (fun q : active_primes limit => (q : ℕ)) hcoprime
  -- Step 4: the network's map `crt_map` is the same function as Mathlib's matching.
  have hfun_eq : crt_map limit
      = (E : ZMod (primorial_modulus limit) → ∀ q : active_primes limit, ZMod (q : ℕ)) := by
    -- Check it one position and one wheel at a time.
    funext n
    funext q
    -- Both "reduce onto this wheel" maps respect addition and multiplication and start from the
    -- same place, and there is only one such map, so they agree.
    have hring_eq :
        ZMod.castHom (active_prime_dvd_primorial_modulus limit q q.2) (ZMod (q : ℕ))
          = (Pi.evalRingHom (fun q : active_primes limit => ZMod (q : ℕ)) q).comp
              E.toRingHom := by
      apply Subsingleton.elim
    -- Write the network's map as reduction onto the wheel.
    change (ZMod.castHom (active_prime_dvd_primorial_modulus limit q q.2) (ZMod (q : ℕ))) n
      = E n q
    calc (ZMod.castHom (active_prime_dvd_primorial_modulus limit q q.2) (ZMod (q : ℕ))) n
        = ((Pi.evalRingHom (fun q : active_primes limit => ZMod (q : ℕ)) q).comp
            E.toRingHom) n := by
          rw [hring_eq]
      _ = E n q := by simp [Pi.evalRingHom_apply]
  -- Since the two maps are the same, the network's map inherits Mathlib's one-for-one matching.
  rw [hfun_eq]
  exact E.bijective

end RNS.CRT

#print axioms RNS.CRT.crt_map_bijective_holds
