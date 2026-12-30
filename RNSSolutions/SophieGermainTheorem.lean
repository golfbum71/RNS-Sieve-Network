/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.SophieGermainTheorem.Conclusions
import RNSNetwork.Nodes.GermainAuxiliary.Conclusions

/-!
# Proofs for SophieGermainTheorem

Imports claims only, never other nodes' proofs. Sophie Germain's theorem is
Germain's general theorem (`GermainAuxiliary.auxiliary_prime_theorem`) applied
to the wheel of size `2p + 1`, which is auxiliary for a Sophie Germain prime
`p` (`GermainAuxiliary.sophie_germain_wheel_auxiliary`, from the three `p`-th
power positions of node `SophieGermainPowers`). Fermat's first case is
`GermainAuxiliary.fermat_first_case_of_auxiliary` applied to the same wheel.
The steps are joined in `RNSSolutions/Assemble.lean`.
-/

namespace RNS.SophieGermainTheorem

/-- **Sophie Germain's theorem**, from Germain's general theorem and the auxiliary wheel of size
`2p + 1`. -/
theorem sophie_germain_theorem_step (hthm : RNS.GermainAuxiliary.auxiliary_prime_theorem)
    (haux : RNS.GermainAuxiliary.sophie_germain_wheel_auxiliary) : sophie_germain_theorem := by
  intro p hp hq x y z h
  exact hthm p (2 * p + 1) (haux p hp hq) x y z h

/-- **Fermat's first case for Sophie Germain primes**, from Fermat's first case for an auxiliary
prime and the auxiliary wheel of size `2p + 1`. -/
theorem fermat_first_case_step (hferm : RNS.GermainAuxiliary.fermat_first_case_of_auxiliary)
    (haux : RNS.GermainAuxiliary.sophie_germain_wheel_auxiliary) : fermat_first_case := by
  intro p hp hp2 hq x y z h
  exact hferm p (2 * p + 1) hp2 (haux p hp hq) x y z h

end RNS.SophieGermainTheorem

#print axioms RNS.SophieGermainTheorem.sophie_germain_theorem_step
#print axioms RNS.SophieGermainTheorem.fermat_first_case_step
