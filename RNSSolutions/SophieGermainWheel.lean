/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.Wheel6.Conclusions
import RNSNetwork.Nodes.WheelOrder.Conclusions
import RNSNetwork.Nodes.SophieGermainWheel.Conclusions

/-!
# Proofs for SophieGermainWheel

Imports claims only. The column claim is a step from
`Wheel6.prime_gt_three_is_candidate` (`h_w6`); the last-digit claim is a step
from `WheelOrder.prime_gt_five_digit_ok` (`h_d5`). Tactic proofs are copied
from `sophie_germain_wheel.lean`, with those two calls replaced by the
hypotheses.
-/

namespace RNS.SophieGermainWheel

/-- **Step:** `Wheel6` implies Sophie Germain primes above 3 sit in the 6n-1
column. -/
theorem sophie_germain_mod_six_step (h_w6 : RNS.Wheel6.prime_gt_three_is_candidate) :
    sophie_germain_mod_six := by
  unfold sophie_germain_mod_six
  -- Take a Sophie Germain prime above 3.
  intro p hp hgt
  -- Split it into "p is prime" and "2p + 1 is prime".
  obtain ⟨hp_prime, hq_prime⟩ := hp
  -- By Wheel6, p leaves remainder 1 or 5 on division by 6.
  have hcand := h_w6 p hp_prime hgt
  unfold is_candidate at hcand
  simp only [Bool.or_eq_true, beq_iff_eq] at hcand
  -- Two cases.
  rcases hcand with h1 | h5
  -- Remainder 1 is impossible:
  · exfalso
    -- write p = 6k + 1;
    obtain ⟨k, hk⟩ : ∃ k, p = 6 * k + 1 := ⟨p / 6, by omega⟩
    -- then 2p + 1 = 12k + 3 = 3(4k + 1) is a multiple of 3;
    have h3dvd : (3 : Nat) ∣ (2 * p + 1) := ⟨4 * k + 1, by rw [hk]; ring⟩
    -- a prime multiple of 3 is 3 itself, but 2p + 1 is much bigger. Contradiction.
    rcases hq_prime.eq_one_or_self_of_dvd 3 h3dvd with hc | hc <;> omega
  -- Remainder 5 is what we wanted.
  · exact h5

/-- **Step.** A Sophie Germain prime never ends in 7: then 2p + 1 would end in 5. -/
private theorem not_ends_in_seven_aux (p : Nat) (hp : sophie_germain p) : p % 10 ≠ 7 := by
  -- Keep the fact that 2p + 1 is prime.
  obtain ⟨_, hq_prime⟩ := hp
  -- Suppose p ends in 7.
  intro h7
  -- Write p = 10k + 7.
  obtain ⟨k, hk⟩ : ∃ k, p = 10 * k + 7 := ⟨p / 10, by omega⟩
  -- Then 2p + 1 = 20k + 15 = 5(4k + 3) is a multiple of 5.
  have h5dvd : (5 : Nat) ∣ (2 * p + 1) := ⟨4 * k + 3, by rw [hk]; ring⟩
  -- A prime multiple of 5 is 5 itself, but 2p + 1 is at least 15. Contradiction.
  rcases hq_prime.eq_one_or_self_of_dvd 5 h5dvd with hc | hc <;> omega

/-- The claim `sophie_germain_not_ends_in_seven`: it is exactly the step above. -/
theorem sophie_germain_not_ends_in_seven_holds : sophie_germain_not_ends_in_seven := by
  unfold sophie_germain_not_ends_in_seven
  exact not_ends_in_seven_aux

/-- **Step:** the last-digit wheel implies a Sophie Germain prime above 5 ends
in 1, 3 or 9. -/
theorem sophie_germain_last_digit_step (h_d5 : RNS.WheelOrder.prime_gt_five_digit_ok) :
    sophie_germain_last_digit := by
  unfold sophie_germain_last_digit
  -- Take a Sophie Germain prime above 5.
  intro p hp hgt
  -- It does not end in 7 (step above).
  have hne7 := not_ends_in_seven_aux p hp
  obtain ⟨hp_prime, _⟩ := hp
  -- By WheelOrder, a prime above 5 ends in 1, 3, 7 or 9.
  have hdigit := h_d5 p hp_prime hgt
  unfold digit_ok at hdigit
  simp only [Bool.or_eq_true, beq_iff_eq] at hdigit
  -- Remove 7 from that list.
  omega

end RNS.SophieGermainWheel

#print axioms RNS.SophieGermainWheel.sophie_germain_mod_six_step
#print axioms RNS.SophieGermainWheel.sophie_germain_not_ends_in_seven_holds
#print axioms RNS.SophieGermainWheel.sophie_germain_last_digit_step
