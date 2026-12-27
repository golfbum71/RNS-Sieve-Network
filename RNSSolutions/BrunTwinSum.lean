/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunTwinSum.Conclusions
import RNSNetwork.Nodes.BrunTheorem.Conclusions

/-!
# Proofs for BrunTwinSum

Imports claims only. `brun_sum_finite` is a step from
`BrunTheorem.brun_theorem`, taken as a named hypothesis: both are the
summability of `BrunTheorem.twin_reciprocal`. The arrow is joined in
`RNSSolutions/Assemble.lean`.
-/

namespace RNS.BrunTwinSum

/-- The claim `brun_sum_finite`, from Brun's theorem (`BrunTheorem.brun_theorem`) as a named
hypothesis. -/
theorem brun_sum_finite_step (h : RNS.BrunTheorem.brun_theorem) : brun_sum_finite :=
  -- The claim is Brun's theorem over the same terms.
  h

end RNS.BrunTwinSum

#print axioms RNS.BrunTwinSum.brun_sum_finite_step
