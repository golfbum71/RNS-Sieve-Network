/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# Routine facts about the wheels, shared by several proofs

Small facts read straight off the shared definitions, kept once.

* `prime_of_mem_active_primes`: every active wheel is a prime.
* `w_ap_offsets_of_dvd`: a wheel dividing the spacing of an evenly spaced run
  is covered at one position only.
-/

namespace RNS.WheelFacts

/-- **Routine.** Everything in the list of active wheels is a prime. -/
theorem prime_of_mem_active_primes {limit q : Nat} (hq : q ∈ active_primes limit) :
    q.Prime := by
  -- The active wheels are the primes below the limit, picked out by a filter; read off the "is
  -- prime" part.
  unfold active_primes at hq
  exact (Finset.mem_filter.mp hq).2

/-- **Step.** When the wheel divides the spacing, every term of the run has remainder 0, so the run
covers exactly one position of that wheel. -/
theorem w_ap_offsets_of_dvd {d k p : Nat} (hdvd : p ∣ d) (hk : 1 ≤ k) :
    w (ap_offsets d k) p = 1 := by
  unfold w ap_offsets
  -- The covered positions are the remainders of the terms.
  simp only [Finset.image_image, Function.comp_def]
  -- Show that set is exactly {0}.
  have himg : (Finset.range k).image (fun i => i * d % p) = {0} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    constructor
    -- Every term is a multiple of the spacing, hence of the wheel, so its remainder is 0.
    · rintro ⟨i, _, rfl⟩
      obtain ⟨c, hc⟩ := hdvd.mul_left i
      rw [hc]
      exact Nat.mul_mod_right p c
    -- Conversely, 0 is the remainder of the first term (the term 0 itself).
    · rintro rfl
      exact ⟨0, by omega, by simp⟩
  -- A one-element set has size one.
  rw [himg]
  exact Finset.card_singleton 0

end RNS.WheelFacts
