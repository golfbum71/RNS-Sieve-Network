/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.Wheel6.Conclusions

/-!
# Proof for Wheel6

Proves `RNS.Wheel6.prime_gt_three_is_candidate`. The tactic proof is copied
unchanged from `prime_gt_three_is_candidate` in `rns_sieve_6.lean`, Part A,
Step 1, after unfolding the stated claim.

Idea: a prime above 3 is divisible by neither 2 nor 3 (either would force it
to equal that small prime), and the only remainders on division by 6 that
avoid both are 1 and 5.
-/

namespace RNS.Wheel6

/-- The claim `prime_gt_three_is_candidate`: a prime above 3 leaves remainder 1 or 5 on division by
6. -/
theorem prime_gt_three_is_candidate_holds : prime_gt_three_is_candidate := by
  unfold prime_gt_three_is_candidate
  -- Take a prime larger than 3.
  intro p hp h_gt
  -- It is not even: its only divisors are 1 and itself, and it is neither 1 nor 2.
  have h2 : ¬ (2 ∣ p) := by
    intro hdvd
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  -- It is not a multiple of 3, for the same reason.
  have h3 : ¬ (3 ∣ p) := by
    intro hdvd
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  -- "Candidate" means remainder 1 or 5 on division by 6; restate it as an ordinary statement about
  -- remainders.
  unfold is_candidate
  simp only [Bool.or_eq_true, beq_iff_eq]
  -- Remainders 0, 2, 4 are even and 0, 3 are multiples of 3, so only 1 and 5 are left. Lean's
  -- arithmetic checker does this case check.
  omega

end RNS.Wheel6

#print axioms RNS.Wheel6.prime_gt_three_is_candidate_holds
