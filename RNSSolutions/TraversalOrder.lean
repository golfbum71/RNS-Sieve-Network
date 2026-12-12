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
arithmetic; covering and the winding number use that the rotating wheel is a
prime, so its residues form a field in which the spacing is a nonzero (hence
a unit).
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

/-- **Covers**, proved: in the field of residues the reading map is injective
(cancel the base, then cancel the nonzero spacing), and an injective self-map
of a finite type is a bijection. -/
theorem traversal_covers_holds : traversal_covers := by
  -- Take a prime wheel, a start and a nonzero spacing (all as positions on the wheel).
  intro p hp base step hstep
  -- Tell Lean the wheel is prime, so its positions form a field.
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  -- The reading map never sends two step numbers to the same position:
  have hinj : Function.Injective (fun j : ZMod p => base + step * j) := by
    intro a b h
    -- if start + spacing × a = start + spacing × b,
    change base + step * a = base + step * b at h
    -- cancel the start, then cancel the nonzero spacing, leaving a = b.
    exact mul_left_cancel₀ hstep (add_left_cancel h)
  -- A map from a finite set to itself that never repeats is one-for-one and onto.
  exact Finite.injective_iff_bijective.mp hinj

/-- **Winding number**, proved: in the field of residues a nonzero spacing has
a multiplicative inverse. -/
theorem traversal_winding_holds : traversal_winding := by
  -- Take a prime wheel and a nonzero spacing.
  intro p hp step hstep
  -- Its positions form a field ...
  haveI := Fact.mk hp
  -- ... so the nonzero spacing has an inverse, which is the required number of steps.
  exact ⟨_, mul_inv_cancel₀ hstep⟩

end RNS.TraversalOrder

#print axioms RNS.TraversalOrder.traversal_stride_holds
#print axioms RNS.TraversalOrder.traversal_monotone_holds
#print axioms RNS.TraversalOrder.traversal_covers_holds
#print axioms RNS.TraversalOrder.traversal_winding_holds
