/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib
import RNSNetwork.Nodes.TraversalOrder.Conclusions

/-!
# Proofs for TraversalOrder

Imports claims only, never other nodes' proofs. All four claims are proved
directly: the stride and the monotone rungs are plain remainder and order
arithmetic; covering and the stride's inverse use that the rotating wheel is
a prime, so its residues form a field in which the spacing is a nonzero
residue, hence a unit.
-/

namespace RNS.TraversalOrder

/-- **Stride**, proved: one rung up adds `step`, and the remainder of a sum is
the sum of the remainders. -/
theorem traversal_stride_holds : traversal_stride := by
  -- Take the wheel, the starting rung, the spacing and the rung number.
  intro p base step j
  -- Rung number j + 1 is rung number j plus one more spacing.
  have h : base + (j + 1) * step = (base + j * step) + step := by ring
  -- The remainder of a sum is the remainder of the sum of the remainders.
  rw [h, Nat.add_mod]

/-- **Monotone rungs**, proved: `(j + 1) * step` is `j * step + step`, so the
value rises by exactly `step`. -/
theorem traversal_monotone_holds : traversal_monotone := by
  -- Take the start, the spacing (positive) and the rung number.
  intro base step j hstep
  -- (j + 1) × spacing = j × spacing + spacing.
  have h : (j + 1) * step = j * step + step := by ring
  rw [h]
  -- So the next rung is bigger by exactly the spacing, and the difference is the spacing.
  omega

/-- **Covers**, proved: on a prime wheel the positions form a field, so multiplying by the nonzero
spacing and then adding the start are both one-for-one (Mathlib's `Equiv.mulLeft₀` and
`Equiv.addLeft`). -/
theorem traversal_covers_holds : traversal_covers := by
  intro p hp base step hstep
  haveI := Fact.mk hp
  exact ((Equiv.mulLeft₀ step hstep).trans (Equiv.addLeft base)).bijective

/-- **The stride is invertible**, proved: on a prime wheel a nonzero spacing has an inverse. -/
theorem traversal_stride_invertible_holds : traversal_stride_invertible := by
  intro p hp step hstep
  haveI := Fact.mk hp
  exact ⟨step⁻¹, mul_inv_cancel₀ hstep⟩

end RNS.TraversalOrder

#print axioms RNS.TraversalOrder.traversal_stride_holds
#print axioms RNS.TraversalOrder.traversal_monotone_holds
#print axioms RNS.TraversalOrder.traversal_covers_holds
#print axioms RNS.TraversalOrder.traversal_stride_invertible_holds
