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

With `N` parts and the bound one part, being far means the remainder is from 1
to `N - 1`, i.e. not 0. For the consecutive speeds: if the numerator shares a
factor with the number of runners, the speed (number of runners) / (that factor)
is at the start; if it shares none, a runner could only be at the start if its
speed were a multiple of the number of runners, and every speed is smaller. A
prime shares a factor with a number exactly when it divides it.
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

/-- The claim `consecutive_field`, from `field_size_lonely_iff`. -/
theorem consecutive_field_step (h : field_size_lonely_iff) : consecutive_field := by
  intro k s
  -- There are k speeds, 1 to k.
  have hcard : (Finset.Icc (1 : ℤ) k).card = k := by
    rw [Int.card_Icc]
    simp
  -- Lonely means: no speed v from 1 to k has v × s a multiple of k + 1.
  have key := h (Finset.Icc (1 : ℤ) k) s
  rw [hcard] at key
  rw [key]
  constructor
  -- Suppose the numerator shares a factor d other than 1 with k + 1.
  · intro hall
    by_contra hd
    obtain ⟨d, hdef⟩ : ∃ d : ℕ, d = Int.gcd s ((k + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    have hds : (d : ℤ) ∣ s := by
      rw [hdef]
      exact Int.gcd_dvd_left s _
    have hdN : (d : ℤ) ∣ ((k + 1 : ℕ) : ℤ) := by
      rw [hdef]
      exact Int.gcd_dvd_right s _
    rw [← hdef] at hd
    obtain ⟨t, ht⟩ := hds
    obtain ⟨e, he⟩ := hdN
    -- d is not 0, since it divides k + 1; so it is at least 2,
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, Nat.cast_zero, zero_mul] at he
      omega
    have hd2 : (2 : ℤ) ≤ d := by omega
    -- and the speed e = (k + 1)/d is between 1 and k.
    have he0 : 0 < e := by
      by_contra hle
      have h1 : (d : ℤ) * e ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) (not_lt.mp hle)
      rw [← he] at h1
      omega
    have hek : 2 * e ≤ (d : ℤ) * e := mul_le_mul_of_nonneg_right hd2 he0.le
    rw [← he] at hek
    -- That runner is at the start: e × s = (k + 1) × t. Contradiction.
    refine hall e (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ⟨t, ?_⟩
    rw [he, ht]
    ring
  -- If they share no factor and k + 1 divided v × s for a speed v, it would divide v;
  · intro hgcd v hv hdiv
    have hco : IsCoprime ((k + 1 : ℕ) : ℤ) s := (Int.isCoprime_iff_gcd_eq_one.mpr hgcd).symm
    have h1 : ((k + 1 : ℕ) : ℤ) ∣ v := hco.dvd_of_dvd_mul_right hdiv
    -- but v is between 1 and k.
    rw [Finset.mem_Icc] at hv
    have hle := Int.le_of_dvd (by omega) h1
    omega

/-- The claim `consecutive_field`, proved outright by plugging in the claim above. -/
theorem consecutive_field_holds : consecutive_field :=
  consecutive_field_step field_size_lonely_iff_holds

/-- The claim `consecutive_prime_field`, from `consecutive_field`: a prime shares no factor with a
number exactly when it does not divide it. -/
theorem consecutive_prime_field_step (h : consecutive_field) : consecutive_prime_field := by
  intro k hk s
  rw [h k s, ← Int.isCoprime_iff_gcd_eq_one, isCoprime_comm]
  exact (Nat.prime_iff_prime_int.mp hk).coprime_iff_not_dvd

/-- The claim `consecutive_prime_field`, proved outright by plugging in the claim above. -/
theorem consecutive_prime_field_holds : consecutive_prime_field :=
  consecutive_prime_field_step consecutive_field_holds

end RNS.FieldSizeTimes

#print axioms RNS.FieldSizeTimes.field_size_far_iff_holds
#print axioms RNS.FieldSizeTimes.field_size_lonely_iff_holds
#print axioms RNS.FieldSizeTimes.consecutive_field_holds
#print axioms RNS.FieldSizeTimes.consecutive_prime_field_holds
