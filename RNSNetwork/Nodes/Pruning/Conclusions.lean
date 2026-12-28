/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# Pruning — which starting positions are worth testing

The number of starting positions left to test for an evenly spaced prime run is
an exact product over the wheels, for every spacing. The product is 0 as soon
as some wheel no longer than the run does not divide the spacing. So starting
positions are left only when the Lagrange–Waring condition holds at the wheels
in use: every one of them no longer than the run divides the spacing.

Proof: `RNSSolutions/Pruning.lean`, which assumes
`SurvivorCount.general_survivor_count`. Metadata: `formalization.yaml`.

Source of record: `rns_sieve_6.lean`, Part E
(`valid_starting_residues_card_formula`). The source names the surviving set
`valid_starting_residues d k L`; here it is written out as
`wheel_survivors_gen (ap_offsets d k) L`, which is its definition.
-/

namespace RNS.Pruning

/-- In plain words: For an evenly spaced run of at least one term, the starting positions where no
term of the run is divisible by any wheel (the positions worth testing for runs whose terms all
exceed the limit) number a product over the wheels: wheel − 1 for wheels that divide the spacing,
wheel − (run length) for the others, counted as 0 when the run is at least as long as the wheel.

**Exact pruning count.** For any spacing and a run length of at least 1, the
starting positions of the combined cycle that survive every active wheel number
exactly the product over those wheels of: one fewer than the wheel size where
the wheel divides the spacing, and the run length fewer elsewhere. The
subtraction stops at 0, which is the true count there: a run at least as long
as a wheel that does not divide its spacing always meets that wheel. -/
def card_wheel_survivors_gen_ap_offsets : Prop :=
  ∀ d k L : Nat, 1 ≤ k →
    (wheel_survivors_gen (ap_offsets d k) L).card =
      ∏ q ∈ active_primes L, (if q ∣ d then q - 1 else q - k)

end RNS.Pruning
