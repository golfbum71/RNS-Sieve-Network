/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.ZMod.QuotientRing          -- `ZMod.prodEquivPi` (Chinese Remainder)
import Mathlib.Data.Nat.Prime.Basic            -- `Nat.coprime_primes`
import RNSNetwork.Nodes.CRT.Conclusions
import RNSSolutions.Shared.WheelFacts

/-!
# Proof for CRT

Proves `RNS.CRT.crt_map_bijective`, adapted from `crtMapBijective` in the
`HardyLittlewood` repository.

Idea: the active primes are pairwise coprime, so Mathlib's Chinese Remainder
ring isomorphism `ZMod.prodEquivPi` identifies remainders modulo their product
with tuples of remainders modulo each one. Both that isomorphism and `crt_map`
reduce onto each wheel, so they are the same map and `crt_map` is a bijection
too.
-/

namespace RNS.CRT

open RNS.WheelFacts

/-- **Routine.** Reading one wheel's coordinate of `crt_map` is reducing the position onto that
wheel. -/
private theorem crt_map_apply (limit : Nat) (n : ZMod (primorial_modulus limit))
    (q : active_primes limit) :
    crt_map limit n q = ZMod.castHom
      (show (q : ℕ) ∣ primorial_modulus limit from Finset.dvd_prod_of_mem id q.2)
      (ZMod (q : ℕ)) n := by
  rw [crt_map]

/-- **Key.** For any cycle length equal to the product of the wheels, the map that reduces a
position onto every wheel at once is one-for-one: it is Mathlib's Chinese Remainder matching. -/
private theorem bijective_of_eq_castHom {limit N : Nat}
    (hN : (∏ q : active_primes limit, (q : ℕ)) = N)
    (hdvd : ∀ q : active_primes limit, (q : ℕ) ∣ N)
    (f : ZMod N → ∀ q : active_primes limit, ZMod (q : ℕ))
    (hf : ∀ n q, f n q = ZMod.castHom (hdvd q) (ZMod (q : ℕ)) n) :
    Function.Bijective f := by
  -- Any two different wheels share no common factor (two different primes are coprime).
  have hcoprime :
      Pairwise (Function.onFun Nat.Coprime (fun q : active_primes limit => (q : ℕ))) := by
    intro q q' hne
    have hneq : (q : ℕ) ≠ (q' : ℕ) := fun h => hne (Subtype.ext h)
    exact (Nat.coprime_primes (prime_of_mem_active_primes q.2)
      (prime_of_mem_active_primes q'.2)).mpr hneq
  -- Take the cycle length to be the product itself.
  subst hN
  -- On every wheel the map and Mathlib's matching are both reduction onto that wheel.
  have hfun : f = ⇑(ZMod.prodEquivPi (fun q : active_primes limit => (q : ℕ)) hcoprime) := by
    funext n q
    rw [hf, ZMod.prodEquivPi_apply]
  -- So the map inherits Mathlib's one-for-one matching.
  rw [hfun]
  exact RingEquiv.bijective _

/-- The claim `crt_map_bijective` (Chinese Remainder Theorem): positions on the big cycle match one-
for-one with lists of positions, one on each wheel. -/
theorem crt_map_bijective_holds : crt_map_bijective := by
  unfold crt_map_bijective
  -- Fix the limit, so the wheels are the primes below it.
  intro limit
  -- The product over the wheels, written as Mathlib writes it, is the big cycle.
  have hprodeq : (∏ q : active_primes limit, (q : ℕ)) = primorial_modulus limit := by
    unfold primorial_modulus
    exact Finset.prod_coe_sort (active_primes limit) id
  -- The network's map reduces onto each wheel, so the key lemma applies.
  exact bijective_of_eq_castHom hprodeq (fun q => Finset.dvd_prod_of_mem id q.2)
    (crt_map limit) (crt_map_apply limit)

end RNS.CRT

#print axioms RNS.CRT.crt_map_bijective_holds
