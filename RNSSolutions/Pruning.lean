/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.SurvivorCount.Conclusions
import RNSNetwork.Nodes.Pruning.Conclusions
import RNSSolutions.Shared.WheelFacts

/-!
# Proof for Pruning

Imports claims only. The conclusion is proved as a step from
`SurvivorCount.general_survivor_count`, taken as the hypothesis `h_gen`.

Idea: a wheel dividing the spacing is covered at one position, and any other
wheel is covered at as many positions as the run has terms, until it is full.
Adapted from `rns_sieve_6.lean`, Part E.
-/

namespace RNS.Pruning

open RNS.WheelFacts

/-- **Step:** the whole-cycle survivor count implies the exact pruning
count. -/
theorem card_wheel_survivors_gen_ap_offsets_step
    (h_gen : RNS.SurvivorCount.general_survivor_count) :
    card_wheel_survivors_gen_ap_offsets := by
  unfold card_wheel_survivors_gen_ap_offsets
  -- Take the spacing, run length and limit.
  intro d k L hk
  -- The survivor count is a product over the wheels of (wheel − covered positions).
  rw [h_gen (ap_offsets d k) L]
  -- Compare the two products wheel by wheel.
  apply Finset.prod_congr rfl
  intro q hq
  by_cases hqd : q ∣ d
  -- The wheel divides the spacing: one position covered, so wheel − 1 survive.
  · rw [w_ap_offsets_of_dvd hqd hk, if_pos hqd]
  -- The wheel does not divide the spacing: the run covers `k` positions, so wheel − k survive, or
  -- it covers the whole wheel, so none do.
  · rw [w_ap_offsets_of_not_dvd (prime_of_mem_active_primes hq) hqd, if_neg hqd]
    omega

end RNS.Pruning

#print axioms RNS.Pruning.card_wheel_survivors_gen_ap_offsets_step
