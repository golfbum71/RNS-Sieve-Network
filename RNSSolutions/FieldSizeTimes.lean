/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.FieldSizeTimes.Conclusions
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Int

/-!
# Proofs for FieldSizeTimes

Built clean by `lake build RNSSolutions` on 2026-11-23; `#print axioms` shows only
`propext`, `Classical.choice`, `Quot.sound`.

With `N` parts and the bound one part, being far means the remainder is from 1
to `N - 1`, i.e. not 0. For consecutive speeds and a prime number of runners, a
prime dividing a product divides a factor, and no speed from 1 to one less than
the prime is a multiple of it.
-/

namespace RNS.FieldSizeTimes

open RNS.PileUpLock

/-- The claim `field_size_far_iff`. -/
theorem field_size_far_iff_holds : field_size_far_iff := by
  -- Take N parts (positive) and a point y.
  intro N y hN
  -- N is positive, so the point's remainder r is between 0 and N − 1.
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hr0 : 0 ≤ y % (N : ℤ) := Int.emod_nonneg y (ne_of_gt hN')
  have hr1 : y % (N : ℤ) < N := Int.emod_lt_of_pos y hN'
  -- "Not at the start" means r is not 0.
  rw [Int.dvd_iff_emod_eq_zero]
  -- "Far" means N × r ≥ N and N × (N − r) ≥ N, that is, r ≥ 1 and N − r ≥ 1.
  unfold far
  constructor
  -- If far, r cannot be 0 (the first inequality would fail).
  · rintro ⟨h1, _⟩ h0
    rw [h0] at h1
    linarith
  -- If r is not 0, then r ≥ 1 and N − r ≥ 1,
  · intro h0
    have hr2 : 1 ≤ y % (N : ℤ) := by omega
    have hr3 : 1 ≤ (N : ℤ) - y % (N : ℤ) := by omega
    -- and both inequalities follow.
    constructor
    · nlinarith
    · nlinarith

/-- The claim `field_size_lonely_iff`, from `field_size_far_iff`. -/
theorem field_size_lonely_iff_step (h : field_size_far_iff) : field_size_lonely_iff := by
  intro S s
  -- Lonely means the time is valid and every runner is far.
  unfold lonely_at
  constructor
  -- Each runner far means its position is not the start (claim above), in both directions.
  · rintro ⟨_, hS⟩ v hv
    exact (h _ _ (by omega)).mp (hS v hv)
  · intro hS
    exact ⟨by omega, fun v hv => (h _ _ (by omega)).mpr (hS v hv)⟩

/-- The claim `field_size_lonely_iff`, proved outright by plugging in the claim above. -/
theorem field_size_lonely_iff_holds : field_size_lonely_iff :=
  field_size_lonely_iff_step field_size_far_iff_holds

/-- The claim `consecutive_prime_field`, from `field_size_lonely_iff`. -/
theorem consecutive_prime_field_step (h : field_size_lonely_iff) : consecutive_prime_field := by
  -- Take k with k + 1 prime, and a numerator s.
  intro k hk s
  -- There are k speeds, 1 to k.
  have hcard : (Finset.Icc (1 : ℤ) k).card = k := by
    rw [Int.card_Icc]
    simp
  -- k is at least 1.
  have hk1 : 1 ≤ k := by
    have := hk.two_le
    omega
  -- k + 1 is prime as a whole number with signs too.
  have hp : Prime ((k + 1 : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hk
  -- Lonely means: no speed v from 1 to k has v × s a multiple of k + 1.
  have key := h (Finset.Icc (1 : ℤ) k) s
  rw [hcard] at key
  rw [key]
  -- Two directions.
  constructor
  -- If lonely and k + 1 divided s, then speed 1 times s would be a multiple. Contradiction.
  · intro hall hs
    have h1 : (1 : ℤ) ∈ Finset.Icc (1 : ℤ) k := by
      rw [Finset.mem_Icc]
      constructor
      · exact le_refl _
      · exact_mod_cast hk1
    apply hall 1 h1
    rw [one_mul]
    exact hs
  -- If k + 1 does not divide s, and divided v × s for some speed v,
  · intro hs v hv hdiv
    rw [Finset.mem_Icc] at hv
    -- then (being prime) it divides v or s;
    rcases hp.dvd_or_dvd hdiv with h1 | h1
    -- it cannot divide v (v is between 1 and k),
    · have hle := Int.le_of_dvd (by omega) h1
      push_cast at hle
      omega
    -- and it does not divide s.
    · exact hs h1

/-- The claim `consecutive_prime_field`, proved outright by plugging in the claim above. -/
theorem consecutive_prime_field_holds : consecutive_prime_field :=
  consecutive_prime_field_step field_size_lonely_iff_holds

end RNS.FieldSizeTimes

#print axioms RNS.FieldSizeTimes.field_size_far_iff_holds
#print axioms RNS.FieldSizeTimes.field_size_lonely_iff_holds
#print axioms RNS.FieldSizeTimes.consecutive_prime_field_holds
