/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.Nat.Prime.Basic   -- `Nat.minFac` facts
import Mathlib.Tactic.Push                     -- `push Not`
import RNSNetwork.Nodes.SquareRootShield.Conclusions

/-!
# Proof for SquareRootShield

Proves `RNS.SquareRootShield.square_root_shield`. The tactic proof is the one
from `squareRootShield` in the `HardyLittlewood` repository (already compiled
on this Lean version), with the two private helpers written out in place.

Idea: a prime has no prime factor smaller than itself. Conversely, a number
that is not prime has some divisor between 2 and its square root (Mathlib's
`Nat.prime_def_le_sqrt`); that divisor's smallest prime factor is then a prime
factor of the number, smaller than it, and at most the square root of the
ceiling.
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

/-- The claim `square_root_shield`: below the ceiling, primality is decided by the primes up to the
square root of the ceiling. -/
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
    -- Mathlib: a number is prime exactly when nothing from 2 up to its square root divides it.
    have hiff := Nat.prime_def_le_sqrt (p := x)
    -- So some number from 2 up to its square root does divide it.
    have hstep : ¬ ∀ m, 2 ≤ m → m ≤ x.sqrt → ¬ m ∣ x := by
      intro hall
      exact hxp (hiff.mpr ⟨hx2, hall⟩)
    push Not at hstep
    -- Call that divisor `m`.
    obtain ⟨m, hm2, hmle, hmdvd⟩ := hstep
    -- Let `p` be the smallest prime factor of `m`.
    set p := m.minFac with hp_def
    have hm1 : m ≠ 1 := by omega
    -- `p` is prime ...
    have hp_prime : p.Prime := Nat.minFac_prime hm1
    have hp_dvd_m : p ∣ m := Nat.minFac_dvd m
    -- ... divides our number (it divides `m`, which divides the number) ...
    have hp_dvd_x : p ∣ x := hp_dvd_m.trans hmdvd
    -- ... and is no larger than `m`, hence no larger than the number's square root.
    have hp_le_m : p ≤ m := Nat.minFac_le (by omega)
    have hp_le_sqrtx : p ≤ Nat.sqrt x := hp_le_m.trans hmle
    -- The number is at most the ceiling, so its square root is at most the ceiling's square root.
    have hsqrtx_le_sqrtX : Nat.sqrt x ≤ Nat.sqrt X := Nat.sqrt_le_sqrt hxX
    have hp_le_sqrtX : p ≤ Nat.sqrt X := hp_le_sqrtx.trans hsqrtx_le_sqrtX
    -- The square root of a number from 2 on is smaller than the number, so `p` is smaller than the
    -- number.
    have hsqrtx_lt_x : Nat.sqrt x < x := Nat.sqrt_lt_self (by omega)
    have hp_lt_x : p < x := lt_of_le_of_lt hp_le_sqrtx hsqrtx_lt_x
    -- So `p` is a small prime dividing the number, which we assumed impossible.
    exact hnot ⟨p, hp_prime, hp_dvd_x, hp_lt_x, hp_le_sqrtX⟩

end RNS.SquareRootShield

#print axioms RNS.SquareRootShield.square_root_shield_holds
