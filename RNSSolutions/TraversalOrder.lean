/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.TraversalOrder.Conclusions

/-!
# Proofs for TraversalOrder

Imports claims only, never other nodes' proofs. All four claims are proved
directly: the stride and the monotone rungs are plain remainder and
order arithmetic; covering and the winding number use that the rotating
wheel is a prime, so its residues form a field, and the spacing is a nonzero
(a unit) there.
-/

namespace RNS.TraversalOrder

/-- **Stride**, proved: one rung up adds `step`, and the remainder of a sum is
the sum of the remainders. -/
theorem traversal_stride_holds : traversal_stride := by
  intro p base step j
  have h : base + (j + 1) * step = (base + j * step) + step := by ring
  rw [h, Nat.add_mod]

/-- **Monotone rungs**, proved: `(j + 1) * step` is `j * step + step`, so the
value rises by exactly `step`. -/
theorem traversal_monotone_holds : traversal_monotone := by
  intro base step j hstep
  have h : (j + 1) * step = j * step + step := by ring
  rw [h]
  omega

/-- **Covers**, proved: the reading map is injective (cancel the base, then
cancel the nonzero spacing), and an injective self-map of a finite type is a
bijection. -/
theorem traversal_covers_holds : traversal_covers := by
  intro p hp base step hstep
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  have hinj : Function.Injective (fun j : ZMod p => base + step * j) := by
    intro a b h
    change base + step * a = base + step * b at h
    have h2 : step * a = step * b := add_left_cancel h
    have h3 : (Equiv.mulLeft₀ step hstep) a = (Equiv.mulLeft₀ step hstep) b := by
      simpa [Equiv.mulLeft₀_apply] using h2
    exact (Equiv.mulLeft₀ step hstep).injective h3
  exact Finite.injective_iff_bijective.mp hinj

/-- **Winding number**, proved: in the field of residues a nonzero spacing has
an inverse. -/
theorem traversal_winding_holds : traversal_winding := by
  intro p hp step hstep
  haveI := Fact.mk hp
  exact ⟨_, mul_inv_cancel₀ hstep⟩

end RNS.TraversalOrder

#print axioms RNS.TraversalOrder.traversal_stride_holds
#print axioms RNS.TraversalOrder.traversal_monotone_holds
#print axioms RNS.TraversalOrder.traversal_covers_holds
#print axioms RNS.TraversalOrder.traversal_winding_holds
