/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Tactic.NormNum.Prime      -- `norm_num` proving small numbers prime
import RNSNetwork.Nodes.Wheel6.Conclusions
import RNSNetwork.Nodes.GapTracks.Conclusions
import RNSSolutions.Shared.WheelFacts

/-!
# Proofs for GapTracks

Imports claims only. The twin, cousin and forbidden-gap claims are steps from
`Wheel6.prime_gt_three_is_candidate` (`h_w6`), read through the shared
`WheelFacts.mod_six_cases`. Source of record: `twin_cousin_sexy_tracks.lean` and
`prime_gap_track_constraint.lean`.
-/

namespace RNS.GapTracks

/-- **Step:** `Wheel6` implies twin primes start in the 6n-1 column. -/
theorem twin_prime_mod_six_step (h_w6 : RNS.Wheel6.prime_gt_three_is_candidate) :
    twin_prime_mod_six := by
  unfold twin_prime_mod_six
  -- Take twin primes p and p + 2, with p above 3.
  intro p hp_prime hq_prime hgt
  -- By Wheel6, p leaves remainder 1 or 5 on division by 6.
  rcases RNS.WheelFacts.mod_six_cases h_w6 hp_prime hgt with h1 | h5
  -- Remainder 1 is impossible: then p + 2 is a multiple of 3, but it is prime and bigger than 3.
  · have h3dvd : (3 : Nat) ∣ (p + 2) := by omega
    rcases hq_prime.eq_one_or_self_of_dvd 3 h3dvd with hc | hc <;> omega
  -- Remainder 5 is what we wanted.
  · exact h5

/-- **Step:** `Wheel6` implies cousin primes start in the 6n+1 column. -/
theorem cousin_prime_mod_six_step (h_w6 : RNS.Wheel6.prime_gt_three_is_candidate) :
    cousin_prime_mod_six := by
  unfold cousin_prime_mod_six
  -- Take primes p and p + 4, with p above 3.
  intro p hp_prime hq_prime hgt
  -- By Wheel6, p leaves remainder 1 or 5.
  rcases RNS.WheelFacts.mod_six_cases h_w6 hp_prime hgt with h1 | h5
  -- Remainder 1 is what we wanted.
  · exact h1
  -- Remainder 5 is impossible: then p + 4 is a multiple of 3, but it is prime and bigger than 3.
  · have h3dvd : (3 : Nat) ∣ (p + 4) := by omega
    rcases hq_prime.eq_one_or_self_of_dvd 3 h3dvd with hc | hc <;> omega

/-- The claim `sexy_middle_not_always_blocked`: a single example refutes the guess. -/
theorem sexy_middle_not_always_blocked_holds : sexy_middle_not_always_blocked := by
  unfold sexy_middle_not_always_blocked
  -- Suppose the middle number were always composite.
  intro h
  -- For the primes 5 and 11, the middle number is 7 ...
  have heq : sexy_middle 5 = 7 := by decide
  -- ... which is prime.
  have hmid : (sexy_middle 5).Prime := by
    rw [heq]
    norm_num
  -- So the guess fails at 5. Contradiction.
  exact h 5 (by norm_num) (by norm_num) (by norm_num) hmid

/-- **Step:** `Wheel6` implies a gap from the 6n-1 column to a prime never leaves
remainder 4. -/
theorem prime_gap_forbidden_four_from_six_minus_one_step
    (h_w6 : RNS.Wheel6.prime_gt_three_is_candidate) :
    prime_gap_forbidden_four_from_six_minus_one := by
  unfold prime_gap_forbidden_four_from_six_minus_one
  -- Take p below the prime q, with p one below a multiple of 6 (so p is at least 5).
  intro p q hq hpq hptrack
  -- By Wheel6, q leaves remainder 1 or 5; either way q − p leaves remainder 2 or 0, never 4.
  rcases RNS.WheelFacts.mod_six_cases h_w6 hq (by omega) with h1 | h5 <;> omega

/-- **Step:** `Wheel6` implies a gap from the 6n+1 column to a prime never leaves
remainder 2. -/
theorem prime_gap_forbidden_two_from_six_plus_one_step
    (h_w6 : RNS.Wheel6.prime_gt_three_is_candidate) :
    prime_gap_forbidden_two_from_six_plus_one := by
  unfold prime_gap_forbidden_two_from_six_plus_one
  -- Take p above 3 and below the prime q, with p one above a multiple of 6.
  intro p q hq hp3 hpq hptrack
  -- By Wheel6, q leaves remainder 1 or 5; either way q − p leaves remainder 0 or 4, never 2.
  rcases RNS.WheelFacts.mod_six_cases h_w6 hq (by omega) with h1 | h5 <;> omega

/-- The claim `mod_six_eq_of_six_dvd_sub`: a distance that is a multiple of 6 keeps the
remainder. -/
theorem mod_six_eq_of_six_dvd_sub_holds : mod_six_eq_of_six_dvd_sub := by
  unfold mod_six_eq_of_six_dvd_sub
  intro p q hpq hgap
  omega

/-- Corollary of `mod_six_eq_of_six_dvd_sub`: adding 6 keeps the column (true for every number,
prime or not). -/
theorem add_six_mod_six (p : Nat) : p % 6 = (p + 6) % 6 :=
  mod_six_eq_of_six_dvd_sub_holds p (p + 6) (by omega) (by omega)

end RNS.GapTracks

#print axioms RNS.GapTracks.twin_prime_mod_six_step
#print axioms RNS.GapTracks.cousin_prime_mod_six_step
#print axioms RNS.GapTracks.sexy_middle_not_always_blocked_holds
#print axioms RNS.GapTracks.prime_gap_forbidden_four_from_six_minus_one_step
#print axioms RNS.GapTracks.prime_gap_forbidden_two_from_six_plus_one_step
#print axioms RNS.GapTracks.mod_six_eq_of_six_dvd_sub_holds
#print axioms RNS.GapTracks.add_six_mod_six
