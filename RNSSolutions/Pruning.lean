/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Tactic.Push               -- `push Not`
import RNSNetwork.Nodes.SurvivorCount.Conclusions
import RNSNetwork.Nodes.Pruning.Conclusions
import RNSSolutions.Shared.WheelFacts

/-!
# Proof for Pruning

Imports claims only. The conclusion is proved as a step from
`SurvivorCount.general_survivor_count`, taken as the hypothesis `h_gen`.

Idea: a wheel dividing the spacing is covered at one position, and any other
wheel is longer than the run, so it is covered at as many positions as the run
has terms. Adapted from `rns_sieve_6.lean`, Part E.
-/

namespace RNS.Pruning

open RNS.WheelFacts

/-- **Step:** the whole-cycle survivor count implies the exact pruning
count. -/
theorem valid_starting_residues_card_formula_step
    (h_gen : RNS.SurvivorCount.general_survivor_count) :
    valid_starting_residues_card_formula := by
  unfold valid_starting_residues_card_formula
  -- Take the spacing, run length and limit, with every small prime dividing the spacing.
  intro d k L _hd hk hfloor
  -- The survivor count is a product over the wheels of (wheel − covered positions).
  rw [h_gen (ap_offsets d k) L]
  -- Compare the two products wheel by wheel.
  apply Finset.prod_congr rfl
  intro q hq
  -- The wheel is prime.
  have hqp : q.Prime := prime_of_mem_active_primes hq
  -- Two cases.
  by_cases hqd : q ∣ d
  -- The wheel divides the spacing: one position covered, so wheel − 1 survive.
  · rw [w_ap_offsets_of_dvd hqd hk]
    simp [hqd]
  -- The wheel does not divide the spacing: then it is bigger than the run length (every prime up to
  -- the length divides the spacing),
  · have hqk : k < q := by
      by_contra hcon
      push Not at hcon
      exact hqd (hfloor q hqp hcon)
    -- so the run covers `k` positions and wheel − k survive.
    rw [w_ap_offsets_of_not_dvd hqp hqd, min_eq_left (le_of_lt hqk)]
    simp [hqd]

end RNS.Pruning

#print axioms RNS.Pruning.valid_starting_residues_card_formula_step
