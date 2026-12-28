/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.Nat.Prime.Basic   -- `Nat.minFac` facts
import Mathlib.Data.Nat.Sqrt          -- `Nat.le_sqrt'`, `Nat.sqrt_lt_self`
import RNSNetwork.Nodes.SquareRootShield.Conclusions

/-!
# Proof for SquareRootShield

Proves `RNS.SquareRootShield.square_root_shield`. Adapted from
`squareRootShield` in the `HardyLittlewood` repository.

Idea: a prime has no prime factor smaller than itself. Conversely, the square
of a composite number's smallest prime factor is at most the number (Mathlib's
`Nat.minFac_sq_le_self`), so that factor is smaller than the number and at most
the square root of the ceiling.
-/

namespace RNS.SquareRootShield

/-- **Routine.** A prime has no prime factor smaller than itself. -/
private theorem prime_has_no_small_proper_factor (x : Nat) (hx : x.Prime) :
    ¬ ∃ p, p.Prime ∧ p ∣ x ∧ p < x := by
  -- Suppose a smaller prime divided it.
  rintro ⟨p, hp, hpd, hplt⟩
  -- A prime's only divisors are 1 and itself.
  rcases hx.eq_one_or_self_of_dvd p hpd with h1 | h2
  -- The divisor cannot be 1 (a prime is at least 2) ...
  · exact absurd h1 hp.one_lt.ne'
  -- ... and it cannot be the number itself (it is smaller).
  · exact absurd h2 hplt.ne

/-- The claim `square_root_shield`: from 2 up to the ceiling, primality is decided by the primes up
to the square root of the ceiling. -/
theorem square_root_shield_holds : square_root_shield := by
  unfold square_root_shield
  -- Take a number from 2 up to the ceiling.
  intro X x hx2 hxX
  -- Two directions.
  constructor
  -- If the number is prime, no smaller prime divides it at all, so certainly none below the square
  -- root.
  · intro hx hcontra
    obtain ⟨p, hp, hpd, hplt, _⟩ := hcontra
    exact prime_has_no_small_proper_factor x hx ⟨p, hp, hpd, hplt⟩
  -- Conversely, suppose no small prime divides it; show it is prime.
  · intro hnot
    -- Suppose it were not prime.
    by_contra hxp
    -- The square of its smallest prime factor is then at most the number, so that factor is at most
    -- the number's square root,
    have hle_sqrt : x.minFac ≤ Nat.sqrt x :=
      Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hxp)
    -- which is smaller than the number,
    have hlt : x.minFac < x := lt_of_le_of_lt hle_sqrt (Nat.sqrt_lt_self (by omega))
    -- and at most the ceiling's square root.
    have hle_ceiling : x.minFac ≤ Nat.sqrt X := hle_sqrt.trans (Nat.sqrt_le_sqrt hxX)
    -- So it is a small prime dividing the number, which we assumed impossible.
    exact hnot ⟨x.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd x, hlt, hle_ceiling⟩

end RNS.SquareRootShield

#print axioms RNS.SquareRootShield.square_root_shield_holds
