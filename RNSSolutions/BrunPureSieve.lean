/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunPureSieve.Conclusions
import RNSNetwork.Nodes.Sawtooth.Conclusions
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

Idea. For prime wheels, the product of a set of wheels divides a position
exactly when every wheel in the set does, so the multiples of the product
count the positions whose hit set contains the set. Swapping the sums, the
truncated count is a sum over positions of the signed number of subsets, of
size at most the stopping point, of the position's hit set. Grouped by size,
that is the alternating binomial sum up to the stopping point, which Mathlib
evaluates (`Int.alternating_sum_range_choose_eq_choose`): it is 1 for a
survivor (no hits), and for a position with at least one hit it is a single
binomial coefficient with the sign of the stopping point, or 0 once the
stopping point reaches the number of hits.
-/

namespace RNS.BrunPureSieve

/-- **Routine.**

The wheels dividing the position `m`. -/
private def wheels_dividing (W : Finset Nat) (m : Nat) : Finset Nat := W.filter (fun q => q ∣ m)

/-- **Routine.**

Grouping the subsets by size gives the alternating binomial sum. -/
private theorem partial_signed (H : Finset Nat) (t : Nat) :
    ∑ D ∈ H.powerset.filter (fun D => D.card ≤ t), (-1 : ℤ) ^ D.card =
      ∑ j ∈ Finset.range (t + 1), (-1 : ℤ) ^ j * (H.card.choose j : ℤ) := by
  -- Group the subsets by their size j.
  have hmap : ∀ D ∈ H.powerset.filter (fun D => D.card ≤ t), D.card ∈ Finset.range (t + 1) :=
    fun D hD => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hD).2)
  rw [← Finset.sum_fiberwise_of_maps_to' hmap (fun j => (-1 : ℤ) ^ j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  -- The subsets of size j number (size of H choose j).
  have hj' : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfib : (H.powerset.filter (fun D => D.card ≤ t)).filter (fun D => D.card = j) =
      H.powersetCard j := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  rw [hfib, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  exact mul_comm _ _

/-- **Routine.** With no wheels hitting, the alternating sum is 1. -/
private theorem value_zero (t : Nat) :
    ∑ j ∈ Finset.range (t + 1), (-1 : ℤ) ^ j * ((0 : Nat).choose j : ℤ) = 1 := by
  rw [Finset.sum_range_succ']
  simp

/-- **Routine.** With k + 1 wheels hitting, the alternating sum up to t is (−1)^t × (k choose t)
(Mathlib). -/
private theorem value_succ (n t : Nat) :
    ∑ j ∈ Finset.range (t + 1), (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) =
      (-1 : ℤ) ^ t * (n.choose t : ℤ) :=
  Int.alternating_sum_range_choose_eq_choose

/-- **Step.** Stopping at an even size overcounts each position: the sum is at least 1 if no wheel
hits, and at least 0 otherwise. -/
private theorem point_even (H : Finset Nat) (t : Nat) (ht : Even t) :
    (if H.card = 0 then (1 : ℤ) else 0) ≤
      ∑ D ∈ H.powerset.filter (fun D => D.card ≤ t), (-1 : ℤ) ^ D.card := by
  rw [partial_signed]
  -- Only the number k of wheels hitting matters.
  generalize H.card = k
  cases k with
  -- k = 0: the sum is 1.
  | zero =>
    rw [value_zero]
    simp
  -- k ≥ 1: the sum is +(k − 1 choose t), not negative.
  | succ n =>
    rw [value_succ, ht.neg_one_pow, one_mul, if_neg (Nat.add_one_ne_zero n)]
    exact Nat.cast_nonneg _

/-- **Step.** Stopping at an odd size undercounts each position. -/
private theorem point_odd (H : Finset Nat) (t : Nat) (ht : Odd t) :
    ∑ D ∈ H.powerset.filter (fun D => D.card ≤ t), (-1 : ℤ) ^ D.card ≤
      (if H.card = 0 then (1 : ℤ) else 0) := by
  rw [partial_signed]
  generalize H.card = k
  cases k with
  -- k = 0: the sum is 1.
  | zero =>
    rw [value_zero]
    simp
  -- k ≥ 1: the sum is −(k − 1 choose t), not positive.
  | succ n =>
    rw [value_succ, ht.neg_one_pow, neg_one_mul, if_neg (Nat.add_one_ne_zero n)]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)

/-- **Step.** Keeping all sizes up to the number of wheels hitting gives exactly 1 or 0. -/
private theorem point_exact (H : Finset Nat) (t : Nat) (hk : H.card ≤ t) :
    (if H.card = 0 then (1 : ℤ) else 0) =
      ∑ D ∈ H.powerset.filter (fun D => D.card ≤ t), (-1 : ℤ) ^ D.card := by
  rw [partial_signed]
  generalize H.card = k at hk
  cases k with
  -- k = 0: the sum is 1.
  | zero =>
    rw [value_zero]
    simp
  -- k ≥ 1: the binomial (k − 1 choose t) is 0 since k − 1 < t.
  | succ n =>
    rw [value_succ, Nat.choose_eq_zero_of_lt (show n < t by omega), Nat.cast_zero, mul_zero,
      if_neg (Nat.add_one_ne_zero n)]

/-- **Routine.**

For prime wheels, the product of a set of them divides a position exactly
when the set lies inside the position's hit set. -/
private theorem prod_dvd_iff (W : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (D : Finset Nat)
    (hD : D ⊆ W) (m : Nat) : D.prod id ∣ m ↔ D ⊆ wheels_dividing W m := by
  -- Two directions.
  constructor
  -- If the product divides m, each member divides m.
  · intro h q hq
    exact Finset.mem_filter.mpr ⟨hD hq, (Finset.dvd_prod_of_mem id hq).trans h⟩
  -- If each prime divides m, so does their product.
  · intro h
    exact Finset.prod_primes_dvd m (fun a ha => (hW a (hD ha)).prime)
      (fun a ha => (Finset.mem_filter.mp (h ha)).2)

/-- **Routine.**

The truncated count as a sum over positions. -/
private theorem truncated_eq_sum (W : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (N t : Nat) :
    truncated_count W N t = ∑ m ∈ Finset.Ioc 0 N,
      ∑ D ∈ (wheels_dividing W m).powerset.filter (fun D => D.card ≤ t), (-1 : ℤ) ^ D.card := by
  unfold truncated_count
  -- Each term (sign) × (N / product) counts the positions divisible by the product, with the sign.
  have h1 : ∀ D ∈ W.powerset.filter (fun D => D.card ≤ t),
      (-1 : ℤ) ^ D.card * ((N / D.prod id : Nat) : ℤ) =
        ∑ m ∈ Finset.Ioc 0 N, if D.prod id ∣ m then (-1 : ℤ) ^ D.card else 0 := by
    intro D _
    rw [← Nat.Ioc_filter_dvd_card_eq_div, Finset.natCast_card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  -- Swap the sums: positions outside, sets inside.
  rw [Finset.sum_congr rfl h1, Finset.sum_comm (s := W.powerset.filter (fun D => D.card ≤ t))]
  -- For each position, the sets whose product divides it are the sets inside its hit set.
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext D
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hDW, hc⟩, hdvd⟩
    exact ⟨(prod_dvd_iff W hW D hDW m).mp hdvd, hc⟩
  · rintro ⟨hDH, hc⟩
    have hDW : D ⊆ W := fun q hq => (Finset.mem_filter.mp (hDH hq)).1
    exact ⟨⟨hDW, hc⟩, (prod_dvd_iff W hW D hDW m).mpr hDH⟩

/-- **Routine.**

The survivor count as a sum over positions. -/
private theorem survivors_card_eq (W : Finset Nat) (N : Nat) :
    ((survivors_upto W N).card : ℤ) =
      ∑ m ∈ Finset.Ioc 0 N, if (wheels_dividing W m).card = 0 then (1 : ℤ) else 0 := by
  -- A survivor is a position from 1 to N hit by no wheel.
  have hS : survivors_upto W N = (Finset.Ioc 0 N).filter (fun m => (wheels_dividing W m).card = 0) := by
    ext m
    simp only [survivors_upto, wheels_dividing, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, by intro q hq; first | exact h3 hq | exact h3 q hq⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, by intro q hq; first | exact h3 hq | exact h3 q hq⟩
  rw [hS, Finset.natCast_card_filter]

/-- The claim `bonferroni_even`. -/
theorem bonferroni_even_holds : bonferroni_even := by
  intro W N t hW ht
  -- Write both sides as sums over positions and compare position by position.
  rw [survivors_card_eq, truncated_eq_sum W hW]
  exact Finset.sum_le_sum fun m _ => point_even (wheels_dividing W m) t ht

/-- The claim `bonferroni_odd`. -/
theorem bonferroni_odd_holds : bonferroni_odd := by
  intro W N t hW ht
  -- Write both sides as sums over positions and compare position by position.
  rw [survivors_card_eq, truncated_eq_sum W hW]
  exact Finset.sum_le_sum fun m _ => point_odd (wheels_dividing W m) t ht

/-- Going all the way is exact: with every set of wheels kept, the signed sum is the count. -/
private theorem truncated_exact (W : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (N t : Nat)
    (hWt : W.card ≤ t) : ((survivors_upto W N).card : ℤ) = truncated_count W N t := by
  -- Write both sides as sums over positions; each position is hit by at most all the wheels.
  rw [survivors_card_eq, truncated_eq_sum W hW]
  exact Finset.sum_congr rfl fun m _ =>
    point_exact (wheels_dividing W m) t ((Finset.card_filter_le _ _).trans hWt)

/-- **A second route to `Sawtooth.legendre_count`** (Legendre's count), by expanding the sign
of each position. Sawtooth's own proof adds the wheels one at a time
(`BuchstabIdentity.weighted_legendre`); this one shares nothing with it. -/
theorem legendre_count_pointwise : RNS.Sawtooth.legendre_count := by
  intro W x hW
  rw [truncated_exact W hW x W.card le_rfl]
  -- Truncating at all the wheels keeps every set of wheels.
  unfold truncated_count
  rw [Finset.filter_true_of_mem fun D hD => Finset.card_le_card (Finset.mem_powerset.mp hD)]

/-! ## Any function of the position -/

/-- **Routine.**

The wheels dividing `g m`. -/
private def wheels_dividing_value (W : Finset Nat) (g : Nat → Nat) (m : Nat) : Finset Nat :=
  W.filter (fun q => q ∣ g m)

/-- **Routine.** The same divisibility fact, for the value g(m). -/
private theorem prod_dvd_iff_fn (W : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (g : Nat → Nat)
    (D : Finset Nat) (hD : D ⊆ W) (m : Nat) : D.prod id ∣ g m ↔ D ⊆ wheels_dividing_value W g m := by
  constructor
  · intro h q hq
    exact Finset.mem_filter.mpr ⟨hD hq, (Finset.dvd_prod_of_mem id hq).trans h⟩
  · intro h
    exact Finset.prod_primes_dvd (g m) (fun a ha => (hW a (hD ha)).prime)
      (fun a ha => (Finset.mem_filter.mp (h ha)).2)

/-- **Routine.** The truncated count for a function, as a sum over positions. -/
private theorem truncated_fn_eq_sum (W : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (g : Nat → Nat)
    (N t : Nat) :
    truncated_count_fn W g N t = ∑ m ∈ Finset.Ioc 0 N,
      ∑ D ∈ (wheels_dividing_value W g m).powerset.filter (fun D => D.card ≤ t), (-1 : ℤ) ^ D.card := by
  unfold truncated_count_fn
  -- Each term counts the positions m with the product dividing g(m), with the sign.
  have h1 : ∀ D ∈ W.powerset.filter (fun D => D.card ≤ t),
      (-1 : ℤ) ^ D.card * (((Finset.Ioc 0 N).filter (fun m => D.prod id ∣ g m)).card : ℤ) =
        ∑ m ∈ Finset.Ioc 0 N, if D.prod id ∣ g m then (-1 : ℤ) ^ D.card else 0 := by
    intro D _
    rw [Finset.natCast_card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  -- Swap the sums and identify the sets inside the hit set.
  rw [Finset.sum_congr rfl h1, Finset.sum_comm (s := W.powerset.filter (fun D => D.card ≤ t))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext D
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hDW, hc⟩, hdvd⟩
    exact ⟨(prod_dvd_iff_fn W hW g D hDW m).mp hdvd, hc⟩
  · rintro ⟨hDH, hc⟩
    have hDW : D ⊆ W := fun q hq => (Finset.mem_filter.mp (hDH hq)).1
    exact ⟨⟨hDW, hc⟩, (prod_dvd_iff_fn W hW g D hDW m).mpr hDH⟩

/-- **Routine.** The sifted count for a function, as a sum over positions. -/
private theorem sifted_card_eq (W : Finset Nat) (g : Nat → Nat) (N : Nat) :
    ((sifted W g N).card : ℤ) =
      ∑ m ∈ Finset.Ioc 0 N, if (wheels_dividing_value W g m).card = 0 then (1 : ℤ) else 0 := by
  have hS : sifted W g N = (Finset.Ioc 0 N).filter (fun m => (wheels_dividing_value W g m).card = 0) := by
    unfold sifted
    refine Finset.filter_congr fun m _ => ?_
    simp only [wheels_dividing_value, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rw [hS, Finset.natCast_card_filter]

/-- The claim `bonferroni_even_fn`: position by position, as above. -/
theorem bonferroni_even_fn_holds : bonferroni_even_fn := by
  intro W g N t hW ht
  rw [sifted_card_eq, truncated_fn_eq_sum W hW]
  exact Finset.sum_le_sum fun m _ => point_even (wheels_dividing_value W g m) t ht

/-- The claim `bonferroni_odd_fn`: position by position, as above. -/
theorem bonferroni_odd_fn_holds : bonferroni_odd_fn := by
  intro W g N t hW ht
  rw [sifted_card_eq, truncated_fn_eq_sum W hW]
  exact Finset.sum_le_sum fun m _ => point_odd (wheels_dividing_value W g m) t ht

/-- The claim `twin_bonferroni_upper`: the function version with g(n) = n(n + 2). -/
theorem twin_bonferroni_upper_holds : twin_bonferroni_upper := by
  intro W N t hW ht
  exact bonferroni_even_fn_holds W (fun n => n * (n + 2)) N t hW ht

end RNS.BrunPureSieve

#print axioms RNS.BrunPureSieve.bonferroni_even_holds
#print axioms RNS.BrunPureSieve.bonferroni_odd_holds
#print axioms RNS.BrunPureSieve.legendre_count_pointwise
#print axioms RNS.BrunPureSieve.bonferroni_even_fn_holds
#print axioms RNS.BrunPureSieve.bonferroni_odd_fn_holds
#print axioms RNS.BrunPureSieve.twin_bonferroni_upper_holds
