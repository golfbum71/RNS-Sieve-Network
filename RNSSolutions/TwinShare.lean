/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import RNSNetwork.Nodes.SurvivorCount.Conclusions
import RNSNetwork.Nodes.TwinShare.Conclusions

/-!
# Proofs for TwinShare

Imports claims only, never other nodes' proofs. `twin_share_eq_prod` is
proved as a step from `SurvivorCount`'s `twin_survivor_count` and
`general_survivor_count`, taken as named hypotheses; `twin_share_split` is
proved directly.
-/

namespace RNS.TwinShare

open RNS.SurvivorCount

/-- **Routine.**

An active wheel other than 2 is a prime of size at least 3. -/
private theorem three_le_of_mem_erase {limit q : Nat} (hq : q ∈ (active_primes limit).erase 2) :
    q.Prime ∧ 3 ≤ q := by
  -- It is not 2 (it was removed),
  have hq2 : q ≠ 2 := Finset.ne_of_mem_erase hq
  -- it is prime (an active wheel),
  have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2
  -- and primes are at least 2, so it is at least 3.
  have := hqp.two_le
  exact ⟨hqp, by omega⟩

/-- **Routine.**

The pattern `{0}` occupies one position on every wheel. -/
private theorem w_zero (q : Nat) : w ({0} : Finset Nat) q = 1 := by
  -- Every number has remainder 0 on the pattern {0}, so exactly one position is covered.
  simp [w]

/-- The claim `twin_share_eq_prod`.

**The twin share of the cycle**, as a step from the two survivor counts. -/
theorem twin_share_eq_prod_step (htwin : twin_survivor_count) (hgen : general_survivor_count) :
    twin_share_eq_prod := by
  intro limit
  -- Write both survivor counts as products over the wheels.
  rw [htwin limit, hgen {0} limit]
  -- The single pattern covers one position on each wheel.
  simp only [w_zero]
  push_cast
  -- Divide the two products wheel by wheel.
  rw [← Finset.prod_div_distrib]
  -- Take out the wheel of size 2, which contributes 1.
  refine Eq.trans (Finset.prod_erase (active_primes limit) (a := 2) ?_).symm ?_
  · simp
  -- For each odd wheel:
  · refine Finset.prod_congr rfl (fun q hq => ?_)
    -- it is at least 3,
    obtain ⟨_, h3⟩ := three_le_of_mem_erase hq
    -- so the twin pattern covers 2 positions and the subtractions are honest ...
    rw [if_neg (by omega), Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub (by omega : 1 ≤ q)]
    push_cast
    -- ... and the ratio is (wheel − 2)/(wheel − 1).
    ring

/-- The claim `twin_share_split`.

**The twin share, split**, proved. -/
theorem twin_share_split_holds : twin_share_split := by
  intro limit
  -- Combine the two products on the right into one product.
  rw [← Finset.prod_mul_distrib]
  -- Check one odd wheel at a time.
  refine Finset.prod_congr rfl (fun q hq => ?_)
  obtain ⟨_, h3⟩ := three_le_of_mem_erase hq
  -- The wheel is at least 3,
  have h3' : (3 : Real) ≤ q := by exact_mod_cast h3
  -- so wheel − 1 is not 0
  have h1 : (q : Real) - 1 ≠ 0 := ne_of_gt (by linarith)
  -- and the wheel is not 0.
  have h0 : (q : Real) ≠ 0 := ne_of_gt (by linarith)
  -- Clear denominators: (1 − 1/(q−1)²) × (q−1)/q = (q−2)/(q−1), by algebra.
  field_simp
  ring

end RNS.TwinShare

#print axioms RNS.TwinShare.twin_share_split_holds
