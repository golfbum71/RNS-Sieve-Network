/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Tactic.Linarith

/-!
# Routine facts about being far from the start, shared by several proofs

* `far_add_mul`: whole laps do not change whether a point is far from the start.
* `far_mono`: far enough for some number of runners is far enough for more.
-/

namespace RNS.LonelyFacts

open RNS.LonelyRunner

/-- **Routine.** Going round whole laps does not change whether a point is far from the start. -/
theorem far_add_mul (n m : ℕ) (y t : ℤ) : far n m (y + (m : ℤ) * t) ↔ far n m y := by
  unfold far
  rw [Int.add_mul_emod_self_left]

/-- **Routine.** Far enough for `n` runners is far enough for more. -/
theorem far_mono {n n' m : ℕ} {y : ℤ} (hm : 0 < m) (hn : n ≤ n') (h : far n m y) :
    far n' m y := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (n : ℤ) ≤ n' := by exact_mod_cast hn
  -- The remainder is between 0 and m, so a larger n only helps.
  have h0 := Int.emod_nonneg y hm'.ne'
  have h1 := Int.emod_lt_of_pos y hm'
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hn' h0),
    h.2.trans (mul_le_mul_of_nonneg_right hn' (by linarith))⟩

end RNS.LonelyFacts
