/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.SophieGermainTheorem.Conclusions
import RNSNetwork.Nodes.GermainAuxiliary.Conclusions
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Proofs for SophieGermainTheorem

Imports claims only, never other nodes' proofs. Sophie Germain's theorem is
Germain's general theorem (`GermainAuxiliary.auxiliary_prime_theorem`) applied
to the wheel of size `2p + 1`, which is auxiliary for an odd Sophie Germain
prime `p` (`GermainAuxiliary.sophie_germain_wheel_auxiliary`, from the three
`p`-th power positions of node `SophieGermainPowers`); `p = 2` is the one
case the general theorem leaves out, and there a sum of three squares is 0
only when all three are 0. `fermat_first_case` rests on
`sophie_germain_theorem`. The steps are joined in `RNSSolutions/Assemble.lean`.
-/

namespace RNS.SophieGermainTheorem

/-- **Sophie Germain's theorem**, from Germain's general theorem and the auxiliary wheel of size
`2p + 1`. -/
theorem sophie_germain_theorem_step (hthm : RNS.GermainAuxiliary.auxiliary_prime_theorem)
    (haux : RNS.GermainAuxiliary.sophie_germain_wheel_auxiliary) : sophie_germain_theorem := by
  -- Take primes p and 2p + 1 and a solution.
  intro p hp hq x y z h
  rcases hp.eq_two_or_odd' with rfl | hodd
  -- p = 2: a sum of three squares is 0 only when all three are 0.
  · have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    rw [(pow_eq_zero_iff two_ne_zero).mp hx]
    simp
  -- p odd: the wheel of size 2p + 1 is auxiliary for p, so Germain's general theorem applies.
  · have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_odd_iff_even.mpr even_two hodd
    exact hthm p (2 * p + 1) hp2 (haux p hp hp2 hq) x y z h

/-- **Fermat's first case for Sophie Germain primes**, from Sophie Germain's
theorem applied to `x, y, -z`. -/
theorem fermat_first_case_step (hsg : sophie_germain_theorem) : fermat_first_case := by
  -- Take an odd prime p with 2p + 1 prime, and a solution x^p + y^p = z^p.
  intro p hp hp2 hq x y z h
  -- p is odd.
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  -- Then x^p + y^p + (−z)^p = 0.
  have h' : x ^ p + y ^ p + (-z) ^ p = 0 := by
    rw [hodd.neg_pow]
    linear_combination h
  -- Sophie Germain's theorem gives p dividing x × y × (−z), hence x × y × z.
  have := hsg p hp hq x y (-z) h'
  rwa [show x * y * -z = -(x * y * z) by ring, dvd_neg] at this

end RNS.SophieGermainTheorem

#print axioms RNS.SophieGermainTheorem.sophie_germain_theorem_step
#print axioms RNS.SophieGermainTheorem.fermat_first_case_step
