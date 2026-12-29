/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum                    -- `Int.alternating_sum_range_choose_eq_choose`
import Mathlib.Algebra.Ring.Parity                    -- `Even.neg_one_pow`, `Odd.neg_one_pow`
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Squarefree       -- `Nat.coprime_iff_isRelPrime`
import Mathlib.Algebra.Squarefree.Basic  -- `Finset.squarefree_prod_of_pairwise_isCoprime`

/-!
# Routine facts about survivors, shared by several proofs

* `survives_add_mul_prod`: adding a whole number of cycles does not change whether a number
  survives.
* `sum_one_wheel_removed`: Meissel's identity with a value on every number; `filter_one_wheel_removed`
  is the count of the numbers passing a test that multiplying by the new prime carries to another
  test (with the column test it is the column form).
* `prod_dvd_iff`, `prod_div_prod_eq_prod_sdiff`, `prod_squarefree_of_primes`: products of wheels.
* `sum_filter_card_le_eq`: a sum over the sets of at most `t` wheels, grouped by size.
* `ite_card_le_sum_neg_one_pow_of_even`, `sum_neg_one_pow_le_ite_card_of_odd`,
  `ite_card_eq_sum_neg_one_pow_of_le`: Bonferroni's inequalities at one position.
* `lehmer_floor`, `eq_mul_add_one_of_mod_eq_one`: the floor arithmetic behind splitting a cycle
  into `k` equal pieces when the new wheel leaves remainder 1 on division by `k`; `piece_count`:
  the survivor count at the end of each piece, shared by UniformSubdivision and LehmerSplit.
-/

namespace RNS.SurvivorFacts

/-- **Routine.** Adding a whole number of cycles does not change whether a number survives: every
wheel size divides the cycle length. -/
theorem survives_add_mul_prod (W : Finset Nat) (k m : Nat) :
    (∀ q ∈ W, ¬ q ∣ k + m * W.prod id) ↔ (∀ q ∈ W, ¬ q ∣ k) := by
  constructor
  · intro h q hq hdvd
    exact h q hq ((Nat.dvd_add_left
      (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem id hq) m)).mpr hdvd)
  · intro h q hq hdvd
    exact h q hq ((Nat.dvd_add_left
      (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem id hq) m)).mp hdvd)

/-- **Key** (Meissel's identity, with weights). Give every number `k` a value `f k`. The values of
the survivors of `W` and `p` up to `N`, plus the values of `p` times each survivor of `W` up to
`N / p`, add up to the values of the survivors of `W` up to `N`: the survivors that `p` divides are
exactly `p` times the survivors up to `N / p`. -/
theorem sum_one_wheel_removed {M : Type*} [AddCommMonoid M] (f : Nat → M) (W : Finset Nat)
    (p N : Nat) (hp : p.Prime) (hW : ∀ q ∈ W, q.Prime) (hpW : p ∉ W) :
    ∑ k ∈ survivors_upto (insert p W) N, f k + ∑ j ∈ survivors_upto W (N / p), f (p * j)
      = ∑ k ∈ survivors_upto W N, f k := by
  have hp0 : 0 < p := hp.pos
  -- The old survivors that p does not divide are the survivors of W with p added.
  have h1 : (survivors_upto W N).filter (fun k => ¬ p ∣ k) = survivors_upto (insert p W) N := by
    ext k
    simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      forall_eq_or_imp]
    tauto
  -- The old survivors that p divides are p times the old survivors up to N / p.
  have h2 : ∑ k ∈ (survivors_upto W N).filter (fun k => p ∣ k), f k =
      ∑ j ∈ survivors_upto W (N / p), f (p * j) := by
    apply Finset.sum_nbij' (fun k => k / p) (fun j => p * j)
    -- a multiple k = p j of p that survives W gives j, which is at least 1, at most N / p, and
    -- survives W (a wheel dividing j would divide k);
    · intro k hk
      simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      obtain ⟨⟨⟨h1k, hkN⟩, hsurv⟩, hpk⟩ := hk
      obtain ⟨j, rfl⟩ := hpk
      rw [Nat.mul_div_cancel_left j hp0]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases Nat.eq_zero_or_pos j with hj | hj
        · subst hj; simp at h1k
        · exact hj
      · exact (Nat.le_div_iff_mul_le hp0).mpr (by rw [mul_comm]; exact hkN)
      · intro r hr hrj
        exact hsurv r hr (Dvd.dvd.mul_left hrj p)
    -- a survivor j up to N / p gives p j, from 1 to N, surviving W (a wheel dividing p j divides p
    -- or j; it is not p, which is not in W, and it does not divide j);
    · intro j hj
      simp only [survivors_upto, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      obtain ⟨⟨hj1, hjN⟩, hsurv⟩ := hj
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, dvd_mul_right p j⟩
      · have := Nat.mul_pos hp0 hj1
        omega
      · have := (Nat.le_div_iff_mul_le hp0).mp hjN
        rw [mul_comm]; exact this
      · intro r hr hrd
        rcases (Nat.Prime.dvd_mul (hW r hr)).mp hrd with h | h
        · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq (hW r hr) hp).mp h
          subst hrp
          exact hpW hr
        · exact hsurv r hr h
    -- multiplying and dividing undo each other, both ways;
    · intro k hk
      simp only [Finset.mem_filter] at hk
      exact Nat.mul_div_cancel' hk.2
    · intro j _
      exact Nat.mul_div_cancel_left j hp0
    -- and the values agree.
    · intro k hk
      simp only [Finset.mem_filter] at hk
      rw [Nat.mul_div_cancel' hk.2]
  -- Put the two parts together.
  rw [← h1, ← h2]
  exact (add_comm _ _).trans (Finset.sum_filter_add_sum_filter_not _ _ _)

/-- **Key** (Meissel's identity, with a test). Let the test `C'` be what the test `C` says after
multiplying by the new prime `p`. Then the survivors of `W` and `p` up to `N` passing `C`, plus
the survivors of `W` up to `N / p` passing `C'`, are the survivors of `W` up to `N` passing `C`:
`sum_one_wheel_removed` with value 1 on the numbers passing the test and 0 elsewhere. -/
theorem filter_one_wheel_removed (W : Finset Nat) (p N : Nat) (C C' : Nat → Prop)
    [DecidablePred C] [DecidablePred C'] (hp : p.Prime) (hW : ∀ q ∈ W, q.Prime) (hpW : p ∉ W)
    (hC : ∀ j, C (p * j) ↔ C' j) :
    ((survivors_upto (insert p W) N).filter C).card + ((survivors_upto W (N / p)).filter C').card
      = ((survivors_upto W N).filter C).card := by
  have h := sum_one_wheel_removed (fun k => if C k then 1 else 0) W p N hp hW hpW
  simp only [hC] at h
  rwa [← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter] at h

/-- **Routine.** Nothing survives up to 0. -/
theorem survivors_upto_zero (W : Finset Nat) : survivors_upto W 0 = ∅ := by
  simp [survivors_upto]

/-- **Routine.** For distinct primes, being a multiple of every one of them is the same as being a
multiple of their product. -/
theorem prod_dvd_iff {S : Finset Nat} (hS : ∀ q ∈ S, q.Prime) (n : Nat) :
    S.prod id ∣ n ↔ ∀ q ∈ S, q ∣ n :=
  ⟨fun h q hq => (Finset.dvd_prod_of_mem id hq).trans h,
   fun h => Finset.prod_primes_dvd n (fun a ha => (hS a ha).prime) h⟩

/-- **Routine.** The cycle of distinct prime wheels has no square factor. -/
theorem prod_squarefree_of_primes (S : Finset Nat) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (S.prod id) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun a ha b hb hab => ?_)
    (fun p hp => (hS p hp).prime.squarefree)
  -- Two distinct prime wheels share no factor.
  exact Nat.coprime_iff_isRelPrime.mp
    ((Nat.coprime_primes (hS a (Finset.mem_coe.mp ha)) (hS b (Finset.mem_coe.mp hb))).mpr hab)

/-- **Routine.** Dividing the cycle by the product of some of its wheels leaves the product of the
others (the chosen wheels need only be nonzero). -/
theorem prod_div_prod_eq_prod_sdiff (W S : Finset Nat) (hS0 : ∀ q ∈ S, q ≠ 0) (hS : S ⊆ W) :
    W.prod id / S.prod id = (W \ S).prod id := by
  have hpos : 0 < S.prod id := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr hS0)
  -- The whole product is the others' product times the chosen product.
  rw [← Finset.prod_sdiff hS]
  exact Nat.mul_div_cancel _ hpos

/-- **Routine.**

The arithmetic behind the split. If the rotating prime is `k * t + 1` and
`M` is `k` times a quotient `m` plus a remainder below `k`, then `M` times the
prime, divided by `k`, rounds down to `M * t + m`, and that, divided by the
prime, rounds down to `m`. -/
theorem lehmer_floor (M k t m b : Nat) (hab : k * m + b = M) (hb : b < k) :
    M * (k * t + 1) / k = M * t + m ∧ (M * t + m) / (k * t + 1) = m := by
  -- Write M as k × m + b.
  subst hab
  -- b × t is at most k × t.
  have hbt : b * t ≤ k * t := Nat.mul_le_mul (Nat.le_of_lt hb) (Nat.le_refl t)
  -- Expand M × (k t + 1).
  have e2 : (k * m + b) * (k * t + 1) = k * (k * (m * t)) + k * (b * t) + k * m + b := by ring
  -- Expand M × t + m.
  have e5 : (k * m + b) * t + m = k * (m * t) + b * t + m := by ring
  -- Two divisions to check.
  constructor
  -- First: M(kt + 1)/k is M t + m, by checking it is between the two neighbouring multiples of k.
  · apply Nat.div_eq_of_lt_le
    · have e1 : ((k * m + b) * t + m) * k = k * (k * (m * t)) + k * (b * t) + k * m := by ring
      rw [e1, e2]
      omega
    · have e3 : ((k * m + b) * t + m + 1) * k = k * (k * (m * t)) + k * (b * t) + k * m + k := by
        ring
      rw [e2, e3]
      omega
  -- Second: (M t + m)/(kt + 1) is m, by the same kind of check.
  · apply Nat.div_eq_of_lt_le
    · have e4 : m * (k * t + 1) = k * (m * t) + m := by ring
      rw [e4, e5]
      omega
    · have e6 : (m + 1) * (k * t + 1) = k * (m * t) + m + k * t + 1 := by ring
      rw [e5, e6]
      omega

/-- **Routine.** A number above 1 leaving remainder 1 on division by `k` forces `k` to be positive and
the number to be `k * t + 1` for some `t`. -/
theorem eq_mul_add_one_of_mod_eq_one {p k : Nat} (hp : 1 < p) (hpk : p % k = 1) :
    0 < k ∧ ∃ t, k * t + 1 = p := by
  refine ⟨?_, p / k, ?_⟩
  -- k is positive: if k were 0 the remainder would be p itself, not 1.
  · rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.mod_zero] at hpk
      omega
    · exact h
  -- And p = k × (p / k) + 1, since p leaves remainder 1.
  · have := Nat.div_add_mod p k
    omega

/-- **The count at the end of a piece.** Write the new wheel as `p = k t + 1` and split the new
cycle `M p` into `k` equal pieces. Take a count of the new survivors (`new`), one of the old
survivors that repeats with the old cycle `M` (`old`), and a third old count (`div`) that, with
`new`, makes up `old` the way Meissel's identity does (`new N + div (N / p) = old N`). Then at the
end of the `a`-th piece the new count plus `div` on the overhang `a M / k` is `a t` old cycles plus
`old` on the overhang. With the whole count or one column for all three, the overhang terms cancel
and the piece holds `a t` old cycles' worth. -/
theorem piece_count (new old div : Nat → Nat) (M p k t a : Nat) (hp : 1 < p)
    (hpt : k * t + 1 = p) (hrem : ∀ N, new N + div (N / p) = old N)
    (hrep : ∀ K N, old (K * M + N) = K * old M + old N) :
    new (a * (M * p) / k) + div (a * M / k) = a * t * old M + old (a * M / k) := by
  -- k is positive, since p = k t + 1 is above 1.
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  obtain ⟨hE, hEp⟩ := lehmer_floor (a * M) k t (a * M / k) (a * M % k) (Nat.div_add_mod _ _)
    (Nat.mod_lt _ hk)
  rw [hpt] at hE hEp
  -- The end of the piece is a t old cycles plus the overhang,
  have hend : a * (M * p) / k = a * t * M + a * M / k := by
    rw [← Nat.mul_assoc, hE, Nat.mul_right_comm]
  -- and dividing it by p gives the overhang.
  have hdiv : (a * t * M + a * M / k) / p = a * M / k := by
    rw [Nat.mul_right_comm]
    exact hEp
  -- Meissel's identity at the end, then repeat the old cycle a t times.
  have h := hrem (a * t * M + a * M / k)
  rw [hdiv, hrep] at h
  rw [hend]
  exact h

/-- **Routine.** A sum over the sets of at most `t` wheels of a value depending only on the size
groups by size: there are (number of wheels choose `j`) sets of each size `j`. -/
theorem sum_filter_card_le_eq {α M : Type*} [AddCommMonoid M] (s : Finset α) (t : Nat)
    (f : Nat → M) :
    ∑ D ∈ s.powerset.filter (fun D => D.card ≤ t), f D.card =
      ∑ j ∈ Finset.range (t + 1), (s.card.choose j) • f j := by
  have hmap : ∀ D ∈ s.powerset.filter (fun D => D.card ≤ t), D.card ∈ Finset.range (t + 1) :=
    fun D hD => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hD).2)
  rw [← Finset.sum_fiberwise_of_maps_to' hmap f]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  -- The sets of size j among those of size at most t are Mathlib's `powersetCard j`.
  have hfib : (s.powerset.filter (fun D => D.card ≤ t)).filter (fun D => D.card = j) =
      s.powersetCard j := by
    rw [Finset.filter_filter, Finset.powersetCard_eq_filter]
    exact Finset.filter_congr fun D _ => ⟨And.right, fun h => ⟨by omega, h⟩⟩
  rw [hfib, Finset.sum_const, Finset.card_powersetCard]

/-! ### Inclusion–exclusion at one position

For a set `H` (the wheels hitting a position), the signed count of its subsets of size at most `t`
is at least 1 or 0 (the indicator that `H` is empty) when `t` is even, at most it when `t` is odd,
and equal to it once `t` reaches the size of `H` (Bonferroni, pointwise). -/

/-- **Routine.**

Grouping the subsets by size gives the alternating binomial sum. -/
theorem sum_neg_one_pow_card_le_eq {α : Type*} (H : Finset α) (t : Nat) :
    ∑ D ∈ H.powerset.filter (fun D => D.card ≤ t), (-1 : ℤ) ^ D.card =
      ∑ j ∈ Finset.range (t + 1), (-1 : ℤ) ^ j * (H.card.choose j : ℤ) := by
  -- Group the subsets by their size j (shared `SurvivorFacts.sum_filter_card_le_eq`).
  rw [sum_filter_card_le_eq]
  exact Finset.sum_congr rfl fun j _ => by rw [nsmul_eq_mul, mul_comm]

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
theorem ite_card_le_sum_neg_one_pow_of_even {α : Type*} (H : Finset α) (t : Nat)
    (ht : Even t) :
    (if H.card = 0 then (1 : ℤ) else 0) ≤
      ∑ D ∈ H.powerset.filter (fun D => D.card ≤ t), (-1 : ℤ) ^ D.card := by
  rw [sum_neg_one_pow_card_le_eq]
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
theorem sum_neg_one_pow_le_ite_card_of_odd {α : Type*} (H : Finset α) (t : Nat)
    (ht : Odd t) :
    ∑ D ∈ H.powerset.filter (fun D => D.card ≤ t), (-1 : ℤ) ^ D.card ≤
      (if H.card = 0 then (1 : ℤ) else 0) := by
  rw [sum_neg_one_pow_card_le_eq]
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

/-- **Step.** Keeping all sizes up to the number of wheels hitting gives exactly 1 or 0: then every
subset is kept, and the full alternating sum is Mathlib's `Finset.sum_powerset_neg_one_pow_card`. -/
theorem ite_card_eq_sum_neg_one_pow_of_le {α : Type*} [DecidableEq α] (H : Finset α) (t : Nat)
    (hk : H.card ≤ t) :
    (if H.card = 0 then (1 : ℤ) else 0) =
      ∑ D ∈ H.powerset.filter (fun D => D.card ≤ t), (-1 : ℤ) ^ D.card := by
  rw [Finset.filter_true_of_mem fun D hD =>
      (Finset.card_le_card (Finset.mem_powerset.mp hD)).trans hk,
    Finset.sum_powerset_neg_one_pow_card]
  simp only [Finset.card_eq_zero]

end RNS.SurvivorFacts

