/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.QuadraticCharSum.Conclusions
import RNSSolutions.Shared.QuadraticCharFacts

/-!
# Proofs for QuadraticCharSum

Each claim is a general lemma of `RNSSolutions/Shared/QuadraticCharFacts.lean` (over any finite
field of odd characteristic) read on a prime wheel.
-/

namespace RNS.QuadraticCharSum

open RNS.QuadraticCharFacts

/-- **Routine.** On an odd prime wheel, 2 is not the characteristic. -/
theorem ringChar_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hp2

/-- The claim `pair_char_sum_distinct`: the general lemma on a prime wheel. -/
theorem pair_char_sum_distinct_holds : pair_char_sum_distinct := by
  intro p _ hp2 a b hab
  exact quadraticChar_sum_add_mul_add_eq_neg_one (ringChar_ne_two hp2) hab

/-- The claim `pair_char_sum_equal`: the general lemma, with field size the wheel size. -/
theorem pair_char_sum_equal_holds : pair_char_sum_equal := by
  intro p _ a
  rw [quadraticChar_sum_add_mul_self_add, ZMod.card]

/-- The claim `quadratic_char_sum`: the general lemma on a prime wheel. -/
theorem quadratic_char_sum_holds : quadratic_char_sum := by
  intro p _ hp2 b c hdisc
  exact quadraticChar_sum_quadratic_eq_neg_one (ringChar_ne_two hp2) hdisc

end RNS.QuadraticCharSum

#print axioms RNS.QuadraticCharSum.pair_char_sum_distinct_holds
#print axioms RNS.QuadraticCharSum.pair_char_sum_equal_holds
#print axioms RNS.QuadraticCharSum.quadratic_char_sum_holds
