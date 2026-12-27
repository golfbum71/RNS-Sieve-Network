/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# AlpogeRH — the Riemann hypothesis (outside source: Alpöge, 2026, Lean)

Every nontrivial zero of the Riemann zeta function has real part one half,
in Mathlib's wording (`RiemannHypothesis`). Levent Alpöge released a Lean
proof on 2026-11-20 (about 17 million lines, reported to depend only on Mathlib); the
Lean FRO and the Mathlib Initiative certified the statement and the proof on
2026-11-21. That proof is not rebuilt in this repository, so nodes that use
the Riemann hypothesis take this claim as a named hypothesis.

Metadata: `formalization.yaml`.
-/

namespace RNS.AlpogeRH

/-- In plain words: Every nontrivial zero of the Riemann zeta function lies on the line where the
real part is one half (taken from Alpöge's outside Lean proof, 2026).

**The Riemann hypothesis**, as stated in Mathlib (outside proof: Alpöge,
2026). -/
def riemann_hypothesis : Prop := RiemannHypothesis

end RNS.AlpogeRH
