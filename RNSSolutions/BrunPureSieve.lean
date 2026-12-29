/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunPureSieve.Conclusions
import RNSNetwork.Nodes.Sawtooth.Conclusions
import RNSSolutions.Shared.SurvivorFacts
import Mathlib.Data.Nat.Factorization.Basic           -- `Nat.Ioc_filter_dvd_card_eq_div`
import Mathlib.Data.Nat.Choose.Sum                    -- `Int.alternating_sum_range_choose_eq_choose`
import Mathlib.Algebra.BigOperators.Associated        -- `Finset.prod_primes_dvd`
import Mathlib.Algebra.BigOperators.Ring.Finset       -- `Finset.natCast_card_filter`
import Mathlib.Algebra.Order.BigOperators.Group.Finset -- `Finset.sum_le_sum`
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma -- `Finset.sum_comm`
import Mathlib.Algebra.Ring.Parity                    -- `Even.neg_one_pow`, `Odd.neg_one_pow`

/-!
# Proofs for BrunPureSieve

Imports claims only, never other nodes' proofs. Rests on no other node.

Idea. The results are proved for any function `g` of the position, and the
plain ones are the case `g = id`. For prime wheels, the product of a set of
wheels divides `g m` exactly when every wheel in the set does, so the
positions where the product divides `g m` are those whose hit set contains
the set. Swapping the sums, the
truncated count is a sum over positions of the signed number of subsets, of
size at most the stopping point, of the position's hit set. Grouped by size,
that is the alternating binomial sum up to the stopping point, which Mathlib
evaluates (`Int.alternating_sum_range_choose_eq_choose`): it is 1 for a
survivor (no hits), and for a position with at least one hit it is a single
binomial coefficient with the sign of the stopping point, or 0 once the
stopping point reaches the number of hits.
-/

namespace RNS.BrunPureSieve

/-! ## Any function of the position -/

/-- **Routine.**

The wheels dividing `g m`. -/
private def wheels_dividing_value (W : Finset Nat) (g : Nat → Nat) (m : Nat) : Finset Nat :=
  W.filter (fun q => q ∣ g m)

/-- **Routine.** The truncated count for a function, as a sum over positions. -/
private theorem truncated_fn_eq_sum (W : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (g : Nat → Nat)
    (N t : Nat) :
    truncated_count_fn W g N t = ∑ m ∈ Finset.Ioc 0 N,
      ∑ D ∈ (wheels_dividing_value W g m).powerset.filter (fun D => D.card ≤ t),
        (-1 : ℤ) ^ D.card := by
  unfold truncated_count_fn
  -- Each term counts the positions m with the product dividing g(m), with the sign.
  have h1 : ∀ D ∈ W.powerset.filter (fun D => D.card ≤ t),
      (-1 : ℤ) ^ D.card * (((Finset.Ioc 0 N).filter (fun m => D.prod id ∣ g m)).card : ℤ) =
        ∑ m ∈ Finset.Ioc 0 N, if D.prod id ∣ g m then (-1 : ℤ) ^ D.card else 0 := by
    intro D _
    rw [Finset.natCast_card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  -- Swap the sums and identify the sets inside the hit set: for prime wheels the product of a set
  -- divides g(m) exactly when each of its wheels does (shared `SurvivorFacts.prod_dvd_iff`).
  rw [Finset.sum_congr rfl h1, Finset.sum_comm (s := W.powerset.filter (fun D => D.card ≤ t))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext D
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hDW, hc⟩, hdvd⟩
    exact ⟨fun q hq => Finset.mem_filter.mpr ⟨hDW hq,
      (RNS.SurvivorFacts.prod_dvd_iff (fun q hq => hW q (hDW hq)) _).mp hdvd q hq⟩, hc⟩
  · rintro ⟨hDH, hc⟩
    have hDW : D ⊆ W := fun q hq => (Finset.mem_filter.mp (hDH hq)).1
    exact ⟨⟨hDW, hc⟩, (RNS.SurvivorFacts.prod_dvd_iff (fun q hq => hW q (hDW hq)) _).mpr
      fun q hq => (Finset.mem_filter.mp (hDH hq)).2⟩

/-- **Routine.** The sifted count for a function, as a sum over positions. -/
private theorem sifted_card_eq (W : Finset Nat) (g : Nat → Nat) (N : Nat) :
    ((sifted W g N).card : ℤ) =
      ∑ m ∈ Finset.Ioc 0 N, if (wheels_dividing_value W g m).card = 0 then (1 : ℤ) else 0 := by
  have hS : sifted W g N =
      (Finset.Ioc 0 N).filter (fun m => (wheels_dividing_value W g m).card = 0) := by
    unfold sifted
    refine Finset.filter_congr fun m _ => ?_
    simp only [wheels_dividing_value, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rw [hS, Finset.natCast_card_filter]

/-- The claim `bonferroni_even_fn`: compare position by position. -/
theorem bonferroni_even_fn_holds : bonferroni_even_fn := by
  intro W g N t hW ht
  rw [sifted_card_eq, truncated_fn_eq_sum W hW]
  exact Finset.sum_le_sum fun m _ => RNS.SurvivorFacts.ite_card_le_sum_neg_one_pow_of_even (wheels_dividing_value W g m) t ht

/-- The claim `bonferroni_odd_fn`: compare position by position. -/
theorem bonferroni_odd_fn_holds : bonferroni_odd_fn := by
  intro W g N t hW ht
  rw [sifted_card_eq, truncated_fn_eq_sum W hW]
  exact Finset.sum_le_sum fun m _ => RNS.SurvivorFacts.sum_neg_one_pow_le_ite_card_of_odd (wheels_dividing_value W g m) t ht

/-! ## The positions themselves: the function `id` -/

/-- **Routine.** The plain truncated count is the function version with `g = id`: the multiples of
the product up to `N` number `N` divided by it (Mathlib's `Nat.Ioc_filter_dvd_card_eq_div`). -/
private theorem truncated_count_eq_fn (W : Finset Nat) (N t : Nat) :
    truncated_count W N t = truncated_count_fn W id N t := by
  unfold truncated_count truncated_count_fn
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  simp only [id_eq]

/-- **Routine.** The survivors are the positions sifted with `g = id`. -/
private theorem survivors_upto_eq_sifted (W : Finset Nat) (N : Nat) :
    survivors_upto W N = sifted W id N := by
  ext m
  simp only [survivors_upto, sifted, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, id_eq]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩

/-- The claim `bonferroni_even`: the function version with `g = id`. -/
theorem bonferroni_even_holds : bonferroni_even := by
  intro W N t hW ht
  rw [survivors_upto_eq_sifted, truncated_count_eq_fn]
  exact bonferroni_even_fn_holds W id N t hW ht

/-- The claim `bonferroni_odd`: the function version with `g = id`. -/
theorem bonferroni_odd_holds : bonferroni_odd := by
  intro W N t hW ht
  rw [survivors_upto_eq_sifted, truncated_count_eq_fn]
  exact bonferroni_odd_fn_holds W id N t hW ht

/-- Going all the way is exact: with every set of wheels kept, the signed sum is the count. -/
private theorem truncated_exact (W : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (N t : Nat)
    (hWt : W.card ≤ t) : ((survivors_upto W N).card : ℤ) = truncated_count W N t := by
  -- Write both sides as sums over positions; each position is hit by at most all the wheels.
  rw [survivors_upto_eq_sifted, truncated_count_eq_fn, sifted_card_eq, truncated_fn_eq_sum W hW]
  exact Finset.sum_congr rfl fun m _ =>
    RNS.SurvivorFacts.ite_card_eq_sum_neg_one_pow_of_le (wheels_dividing_value W id m) t ((Finset.card_filter_le _ _).trans hWt)

/-- **A second route to `Sawtooth.legendre_count`** (Legendre's count), by expanding the sign
of each position. Sawtooth's own proof adds the wheels one at a time
(`BuchstabIdentity.weighted_legendre`); this one shares nothing with it. -/
theorem legendre_count_holds : RNS.Sawtooth.legendre_count := by
  intro W x hW
  rw [truncated_exact W hW x W.card le_rfl]
  -- Truncating at all the wheels keeps every set of wheels.
  unfold truncated_count
  rw [Finset.filter_true_of_mem fun D hD => Finset.card_le_card (Finset.mem_powerset.mp hD)]

end RNS.BrunPureSieve

#print axioms RNS.BrunPureSieve.bonferroni_even_holds
#print axioms RNS.BrunPureSieve.bonferroni_odd_holds
#print axioms RNS.BrunPureSieve.legendre_count_holds
#print axioms RNS.BrunPureSieve.bonferroni_even_fn_holds
#print axioms RNS.BrunPureSieve.bonferroni_odd_fn_holds
