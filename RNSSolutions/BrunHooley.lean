/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunHooley.Conclusions
import RNSNetwork.Nodes.BrunTruncation.Conclusions
import RNSSolutions.Shared.SurvivorFacts
import Mathlib

/-!
# Proofs for BrunHooley

Imports claims only, never other nodes' proofs. The bound rests on `BrunTruncation` (claims
taken as hypotheses, joined in `Assemble`); Bonferroni at one position is the shared
`SurvivorFacts.ite_card_le_sum_neg_one_pow_of_even`.

Idea. The expansion is distributivity: a product of sums is the sum over one
choice from each factor of the product of the choices (`Finset.prod_sum`).
For the upper-sieve property: each range's sieve sum is at least its
indicator (1 if no wheel of the range divides the number, 0 otherwise), and
these indicators are at least 0, so the product of the sieve sums is at least
the product of the indicators, which is 1 exactly when no wheel of any range
divides the number, and at least 0 otherwise.
-/

namespace RNS.BrunHooley

/-- The claim `combined_eq_product`. -/
theorem combined_eq_product_holds : combined_eq_product := by
  intro I P wt n
  -- Write both sums out:
  unfold combined_sieve_sum sieve_sum
  -- a product of sums over each range equals the sum over all choices of the products
  -- (distributivity).
  exact (Finset.prod_sum I (fun i => (P i).powerset)
    (fun i D => if (∀ q ∈ D, q ∣ n) then wt i D else 0)).symm

/-- **Routine.** At a number, the indicator that no wheel of any range divides it is at most any
product of nonnegative bounds on the ranges' indicators. -/
private theorem indicator_le_prod {I : Finset ℕ} {P : ℕ → Finset ℕ} {n : ℕ} {F : ℕ → ℝ}
    (hle : ∀ i ∈ I, (if ∀ q ∈ P i, ¬ q ∣ n then (1 : ℝ) else 0) ≤ F i) :
    (if ∀ i ∈ I, ∀ q ∈ P i, ¬ q ∣ n then (1 : ℝ) else 0) ≤ ∏ i ∈ I, F i := by
  -- Each range's 1-or-0 is not negative.
  have hind : ∀ i ∈ I, (0 : ℝ) ≤ if ∀ q ∈ P i, ¬ q ∣ n then (1 : ℝ) else 0 := by
    intro i _
    split_ifs <;> norm_num
  calc (if ∀ i ∈ I, ∀ q ∈ P i, ¬ q ∣ n then (1 : ℝ) else 0)
      -- the all-wheels indicator is at most the product of the range indicators (equal when every
      -- range passes, 0 otherwise);
      ≤ ∏ i ∈ I, (if ∀ q ∈ P i, ¬ q ∣ n then (1 : ℝ) else 0) := by
        by_cases h : ∀ i ∈ I, ∀ q ∈ P i, ¬ q ∣ n
        · rw [if_pos h]
          exact le_of_eq (Finset.prod_eq_one (fun i hi => if_pos (h i hi))).symm
        · rw [if_neg h]
          exact Finset.prod_nonneg hind
    -- and each range indicator is at most its bound, so the products compare.
    _ ≤ ∏ i ∈ I, F i := Finset.prod_le_prod₀ hind hle

/-- The claim `product_upper_sieve` (Ford, Lemma 2.1). -/
theorem product_upper_sieve_holds : product_upper_sieve := by
  intro I P wt hup n
  -- Rewrite the combined sum as the product of the range sums, each at least its indicator.
  rw [combined_eq_product_holds]
  exact indicator_le_prod fun i hi => hup i hi n

#print axioms RNS.BrunHooley.combined_eq_product_holds
#print axioms RNS.BrunHooley.product_upper_sieve_holds

/-! ## The Brun–Hooley bound (Ford, Theorem 2.3)

`brun_hooley_bound_step` takes two claims as named hypotheses, the size of the
truncation error (`BrunTruncation.truncation_error`,
`BrunTruncation.esymm_power_bound`); joined in `Assemble`. Bonferroni at one
position is the shared `SurvivorFacts.ite_card_le_sum_neg_one_pow_of_even`.

Idea. At one number, Bonferroni with a single position says Brun's stopped
sum over one range is at least the indicator that no wheel of the range
divides it. Multiply over the ranges (as in `product_upper_sieve`) and expand
into a sum over choices. Summing over the positions turns each choice into its
sign times its multiple count, which is `X` times its share product plus its
remainder. The share part factors back into the product of the stopped sums
over the ranges, each at most one minus the shares plus the truncation error,
and the remainder part is at most the sum of the absolute remainders.
-/

/-- **Step.**

Brun's sieve stopped at an even number of wheels is an upper sieve on one
range, at every number: the sets of the range all of whose wheels divide `m`
are the subsets of the wheels dividing `m`, and Bonferroni at one position
(shared `SurvivorFacts`) bounds their signed count below by the indicator. -/
private theorem one_range (P : Finset ℕ) (b m : ℕ) (hb : Even b) :
    (if ∀ q ∈ P, ¬ q ∣ m then (1 : ℝ) else 0) ≤
      ∑ D ∈ small_sets P b, if (∀ q ∈ D, q ∣ m) then (-1 : ℝ) ^ D.card else 0 := by
  -- The wheels of the range dividing m.
  have h := RNS.SurvivorFacts.ite_card_le_sum_neg_one_pow_of_even (P.filter (· ∣ m)) b hb
  -- No wheel divides m exactly when that set is empty,
  have hL : (P.filter (· ∣ m)).card = 0 ↔ ∀ q ∈ P, ¬ q ∣ m := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  -- and the sets all of whose wheels divide m are its subsets.
  have hR : ∑ D ∈ small_sets P b, (if (∀ q ∈ D, q ∣ m) then (-1 : ℝ) ^ D.card else 0) =
      ((∑ D ∈ (P.filter (· ∣ m)).powerset.filter (fun D => D.card ≤ b), (-1 : ℤ) ^ D.card :
        ℤ) : ℝ) := by
    unfold small_sets
    rw [← Finset.sum_filter, Int.cast_sum]
    refine Finset.sum_congr ?_ (fun D _ => by simp)
    ext D
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hDP, hc⟩, hd⟩
      exact ⟨fun q hq => Finset.mem_filter.mpr ⟨hDP hq, hd q hq⟩, hc⟩
    · rintro ⟨hDT, hc⟩
      exact ⟨⟨fun q hq => (Finset.mem_filter.mp (hDT hq)).1, hc⟩,
        fun q hq => (Finset.mem_filter.mp (hDT hq)).2⟩
  rw [hR]
  have h' := (Int.cast_le (R := ℝ)).mpr h
  by_cases hc : ∀ q ∈ P, ¬ q ∣ m
  · rw [if_pos hc]
    rw [if_pos (hL.mpr hc), Int.cast_one] at h'
    exact h'
  · rw [if_neg hc]
    rw [if_neg (fun h0 => hc (hL.mp h0)), Int.cast_zero] at h'
    exact h'

/-- **Step.** The pointwise upper sieve for all the ranges at once: at a number m, the
indicator that no wheel of any range divides m is at most the product of the stopped sums
(Bonferroni, even stopping points), which multiplied out is a sum over choices of one small set
per range. -/
private theorem pointwise_upper_sieve {I : Finset ℕ} {P : ℕ → Finset ℕ} {b : ℕ → ℕ}
    (hb : ∀ i ∈ I, Even (b i)) (m : ℕ) :
    (if ∀ i ∈ I, ∀ q ∈ P i, ¬ q ∣ m then (1 : ℝ) else 0) ≤
      ∑ c ∈ I.pi (fun i => small_sets (P i) (b i)),
        ∏ x ∈ I.attach,
          (if ∀ q ∈ c x.1 x.2, q ∣ m then (-1 : ℝ) ^ (c x.1 x.2).card else 0) := by
  rw [← Finset.prod_sum I (fun i => small_sets (P i) (b i))
    (fun i D => if (∀ q ∈ D, q ∣ m) then (-1 : ℝ) ^ D.card else 0)]
  exact indicator_le_prod fun i hi => one_range (P i) (b i) m (hb i hi)

/-- **Routine.** For one choice c, summing the signed indicator over the positions gives the
sign times the number of positions whose value every chosen wheel divides. -/
private theorem choice_sum_eq (I S : Finset ℕ) (val : ℕ → ℕ) (c : (i : ℕ) → i ∈ I → Finset ℕ) :
    ∑ n ∈ S, ∏ x ∈ I.attach,
        (if ∀ q ∈ c x.1 x.2, q ∣ val n then (-1 : ℝ) ^ (c x.1 x.2).card else 0) =
      (∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card) * (choice_count I S val c : ℝ) := by
  have h1 : ∀ n ∈ S, (∏ x ∈ I.attach,
        (if ∀ q ∈ c x.1 x.2, q ∣ val n then (-1 : ℝ) ^ (c x.1 x.2).card else 0)) =
      if (∀ x ∈ I.attach, ∀ q ∈ c x.1 x.2, q ∣ val n) then
        ∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card else 0 :=
    fun n _ => by
      -- the two sides differ only in how the condition is decided
      rw [Finset.prod_ite_zero]
      split_ifs <;> rfl
  unfold choice_count
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The claim `brun_hooley_bound`, from the even-stopping Bonferroni bound at one position
(shared `SurvivorFacts.ite_card_le_sum_neg_one_pow_of_even`) and the truncation error and power
bound of `BrunTruncation`.-/
theorem brun_hooley_bound_step (htr : RNS.BrunTruncation.truncation_error)
    (hpow : RNS.BrunTruncation.esymm_power_bound) : brun_hooley_bound := by
  -- Take the ranges, stopping points, positions S, values, total X and shares g.
  intro I P b S val X g hb hX hg
  -- the pointwise upper sieve for all the ranges, expanded over choices
  have hpt := pointwise_upper_sieve (P := P) hb
  -- summing over the positions: sign times multiple count
  have hc := choice_sum_eq I S val
  -- the share part factors into the stopped sums of the ranges
  -- (Distributivity in reverse: sum over choices of signed share products = product of the stopped
  -- sums.)
  have hmain : ∑ c ∈ I.pi (fun i => small_sets (P i) (b i)),
        (∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card) *
          ∏ x ∈ I.attach, ∏ q ∈ c x.1 x.2, g q =
      ∏ i ∈ I, RNS.BrunTruncation.trunc_prod (P i) g (b i) := by
    have h2 : ∀ c ∈ I.pi (fun i => small_sets (P i) (b i)),
        (∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card) * ∏ x ∈ I.attach, ∏ q ∈ c x.1 x.2, g q =
          ∏ x ∈ I.attach, ((-1 : ℝ) ^ (c x.1 x.2).card * ∏ q ∈ c x.1 x.2, g q) :=
      fun c _ => (Finset.prod_mul_distrib).symm
    rw [Finset.sum_congr rfl h2]
    unfold RNS.BrunTruncation.trunc_prod
    exact (Finset.prod_sum I (fun i => small_sets (P i) (b i))
      (fun i D => (-1 : ℝ) ^ D.card * ∏ q ∈ D, g q)).symm
  -- each stopped sum lies between the product and the product plus the error
  -- (Truncation error bounds, with the even stopping point making the sign +.)
  have htrunc : ∀ i ∈ I, ∏ q ∈ P i, (1 - g q) ≤ RNS.BrunTruncation.trunc_prod (P i) g (b i) ∧
      RNS.BrunTruncation.trunc_prod (P i) g (b i) ≤ ∏ q ∈ P i, (1 - g q) +
        (∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ) := by
    intro i hi
    obtain ⟨h0, h1⟩ := htr (P i) g (b i) (hg i hi)
    have hp := hpow (P i) g (b i + 1) (fun q hq => (hg i hi q hq).1)
    rw [Even.neg_one_pow (hb i hi), one_mul] at h0 h1
    constructor <;> linarith
  -- Each survival product is not negative.
  have hVnonneg : ∀ i ∈ I, 0 ≤ ∏ q ∈ P i, (1 - g q) :=
    fun i hi => Finset.prod_nonneg (fun q hq => by linarith [(hg i hi q hq).2])
  -- each remainder term is at most its absolute value
  -- (A sign times a remainder is at most the remainder's size.)
  have hrem : ∀ c ∈ I.pi (fun i => small_sets (P i) (b i)),
      (∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card) * choice_remainder I S val X g c ≤
        |choice_remainder I S val X g c| := by
    intro c _
    have habs : |∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card| = 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun x _ => by simp)
    calc (∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card) * choice_remainder I S val X g c
        ≤ |(∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card) * choice_remainder I S val X g c| :=
          le_abs_self _
      _ = |choice_remainder I S val X g c| := by rw [abs_mul, habs, one_mul]
  -- Each signed count is X × (signed share product) + (signed remainder), by the definition of the
  -- remainder.
  have hsplit : ∀ c ∈ I.pi (fun i => small_sets (P i) (b i)),
      (∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card) * (choice_count I S val c : ℝ) =
        X * ((∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card) *
          ∏ x ∈ I.attach, ∏ q ∈ c x.1 x.2, g q) +
        (∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card) * choice_remainder I S val X g c := by
    intro c _
    unfold choice_remainder
    ring
  -- The survivor count is the sum over positions of the all-wheels indicator.
  have hcard : ((sifted_positions I P S val).card : ℝ) =
      ∑ n ∈ S, (if ∀ i ∈ I, ∀ q ∈ P i, ¬ q ∣ val n then (1 : ℝ) else 0) := by
    unfold sifted_positions
    rw [Finset.natCast_card_filter]
  -- Chain:
  calc ((sifted_positions I P S val).card : ℝ)
      = ∑ n ∈ S, (if ∀ i ∈ I, ∀ q ∈ P i, ¬ q ∣ val n then (1 : ℝ) else 0) := hcard
    -- pointwise upper sieve,
    _ ≤ ∑ n ∈ S, ∑ c ∈ I.pi (fun i => small_sets (P i) (b i)),
          ∏ x ∈ I.attach,
            (if ∀ q ∈ c x.1 x.2, q ∣ val n then (-1 : ℝ) ^ (c x.1 x.2).card else 0) :=
        Finset.sum_le_sum (fun n _ => hpt (val n))
    -- swap the sums,
    _ = ∑ c ∈ I.pi (fun i => small_sets (P i) (b i)), ∑ n ∈ S,
          ∏ x ∈ I.attach,
            (if ∀ q ∈ c x.1 x.2, q ∣ val n then (-1 : ℝ) ^ (c x.1 x.2).card else 0) :=
        Finset.sum_comm
    -- count each choice,
    _ = ∑ c ∈ I.pi (fun i => small_sets (P i) (b i)),
          (∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card) * (choice_count I S val c : ℝ) :=
        Finset.sum_congr rfl (fun c _ => hc c)
    -- split into the share part and the remainder part,
    _ = X * ∑ c ∈ I.pi (fun i => small_sets (P i) (b i)),
            (∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card) *
              ∏ x ∈ I.attach, ∏ q ∈ c x.1 x.2, g q +
          ∑ c ∈ I.pi (fun i => small_sets (P i) (b i)),
            (∏ x ∈ I.attach, (-1 : ℝ) ^ (c x.1 x.2).card) * choice_remainder I S val X g c := by
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.mul_sum]
    -- bound the share part by the product of (survival product + error) and the remainder part by
    -- the sizes.
    _ ≤ X * ∏ i ∈ I, (∏ q ∈ P i, (1 - g q) +
            (∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ)) +
          ∑ c ∈ I.pi (fun i => small_sets (P i) (b i)), |choice_remainder I S val X g c| := by
        rw [hmain]
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ hX
          exact Finset.prod_le_prod₀
            (fun i hi => le_trans (hVnonneg i hi) (htrunc i hi).1) (fun i hi => (htrunc i hi).2)
        · exact Finset.sum_le_sum hrem

#print axioms RNS.BrunHooley.brun_hooley_bound_step

/-! ## Ford's form: prime wheels, disjoint ranges, one modulus per choice -/

/-- **Step.** For prime wheels in disjoint ranges, every chosen wheel divides `m` exactly when
the choice's modulus does: the chosen wheels are distinct primes, so their product divides `m`
when each of them does (Mathlib `Finset.prod_primes_dvd`). -/
private theorem dvd_all_iff_modulus_dvd {I : Finset ℕ} {P : ℕ → Finset ℕ} {b : ℕ → ℕ}
    (hP : ∀ i ∈ I, ∀ q ∈ P i, q.Prime) (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i) (P j))
    {c : (i : ℕ) → i ∈ I → Finset ℕ} (hc : c ∈ I.pi (fun i => small_sets (P i) (b i))) (m : ℕ) :
    (∀ x ∈ I.attach, ∀ q ∈ c x.1 x.2, q ∣ m) ↔ choice_modulus I c ∣ m := by
  -- Each chosen set lies in its range,
  have hsub : ∀ x ∈ I.attach, c x.1 x.2 ⊆ P x.1 := by
    intro x _
    have h := Finset.mem_pi.mp hc x.1 x.2
    unfold small_sets at h
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  -- so chosen sets from different ranges share no wheel,
  have hpd : (↑I.attach : Set {x // x ∈ I}).PairwiseDisjoint (fun x => c x.1 x.2) := by
    intro x hx y hy hxy
    exact Finset.disjoint_of_subset_left (hsub x hx) (Finset.disjoint_of_subset_right (hsub y hy)
      (hdis x.1 x.2 y.1 y.2 fun h => hxy (Subtype.ext h)))
  -- and the modulus is the product over the union of the chosen sets.
  unfold choice_modulus
  rw [← Finset.prod_biUnion hpd]
  constructor
  · intro h
    refine Finset.prod_primes_dvd m (fun a ha => ?_) (fun a ha => ?_)
    · obtain ⟨x, hx, ha'⟩ := Finset.mem_biUnion.mp ha
      exact Nat.prime_iff.mp (hP x.1 x.2 a (hsub x hx ha'))
    · obtain ⟨x, hx, ha'⟩ := Finset.mem_biUnion.mp ha
      exact h x hx a ha'
  · intro h x hx q hq
    exact dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_biUnion.mpr ⟨x, hx, hq⟩)) h

/-- The claim `brun_hooley_bound_primes`, from `brun_hooley_bound`: for prime wheels in disjoint
ranges each choice's remainder is its modulus's remainder. -/
theorem brun_hooley_bound_primes_step (hbound : brun_hooley_bound) : brun_hooley_bound_primes := by
  intro I P b S val X g hb hP hdis hX hg
  -- Each choice's remainder is the remainder of its modulus.
  have hrem : ∀ c ∈ I.pi (fun i => small_sets (P i) (b i)),
      |choice_remainder I S val X g c| = |modulus_remainder I S val X g c| := by
    intro c hc
    have hset : S.filter (fun n => ∀ x ∈ I.attach, ∀ q ∈ c x.1 x.2, q ∣ val n) =
        S.filter (fun n => choice_modulus I c ∣ val n) := by
      ext n
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => dvd_all_iff_modulus_dvd hP hdis hc (val n)
    unfold choice_remainder modulus_remainder choice_count
    rw [hset]
  rw [← Finset.sum_congr rfl hrem]
  exact hbound I P b S val X g hb hX hg

#print axioms RNS.BrunHooley.brun_hooley_bound_primes_step

/-! ## The exponential form (Ford, Theorem 2.3) -/

/-- The claim `product_exp_bound`: factor out the products `V`, then Mathlib's
`Real.prod_one_add_le_exp_sum` (a product of `1 + t` is at most `e` to the sum of the `t`). -/
theorem product_exp_bound_holds : product_exp_bound := by
  intro I V E hV hE
  -- V + E = V (1 + E/V) in every factor,
  have hsplit : ∏ i ∈ I, (V i + E i) = (∏ i ∈ I, V i) * ∏ i ∈ I, (1 + E i / V i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [mul_add, mul_one, mul_div_cancel₀ _ (hV i hi).ne']
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i hi => (hV i hi).le)
  -- and the product of the 1 + E/V is at most e to their sum (over the members of I, where
  -- E/V is not negative).
  have h := Real.prod_one_add_le_exp_sum I.attach (f := fun x => E x / V x)
    (fun x => div_nonneg (hE x x.2) (hV x x.2).le)
  calc ∏ i ∈ I, (1 + E i / V i) = ∏ x ∈ I.attach, (1 + E x / V x) :=
        (Finset.prod_attach I fun i => 1 + E i / V i).symm
    _ ≤ Real.exp (∑ x ∈ I.attach, E x / V x) := h
    _ = Real.exp (∑ i ∈ I, E i / V i) := congrArg Real.exp (Finset.sum_attach I fun i => E i / V i)

/-- The claim `brun_hooley_bound_exp`, from `brun_hooley_bound`. -/
theorem brun_hooley_bound_exp_step (hbound : brun_hooley_bound) : brun_hooley_bound_exp := by
  intro I P b S val X g hb hX hg
  -- The product form of the bound.
  have h := hbound I P b S val X g hb hX fun i hi q hq => ⟨(hg i hi q hq).1, (hg i hi q hq).2.le⟩
  -- Each survival product is positive (all shares are below 1).
  have hV : ∀ i ∈ I, 0 < ∏ q ∈ P i, (1 - g q) :=
    fun i hi => Finset.prod_pos (fun q hq => by linarith [(hg i hi q hq).2])
  -- Each error term is not negative.
  have hE : ∀ i ∈ I, 0 ≤ (∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ) := by
    intro i hi
    have hs : 0 ≤ ∑ q ∈ P i, g q := Finset.sum_nonneg (fun q hq => (hg i hi q hq).1)
    positivity
  -- Turn the product of (V + E) into (product of V) × e^(sum of E/V).
  have hexp : ∏ i ∈ I, (∏ q ∈ P i, (1 - g q) +
        (∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ)) ≤
      (∏ i ∈ I, ∏ q ∈ P i, (1 - g q)) *
        Real.exp (∑ i ∈ I, ((∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ)) /
          ∏ q ∈ P i, (1 - g q)) :=
    product_exp_bound_holds I (fun i => ∏ q ∈ P i, (1 - g q))
      (fun i => (∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ)) hV hE
  -- Multiply by X and combine.
  have hmul := mul_le_mul_of_nonneg_left hexp hX
  rw [← mul_assoc] at hmul
  linarith

#print axioms RNS.BrunHooley.product_exp_bound_holds
#print axioms RNS.BrunHooley.brun_hooley_bound_exp_step

/-! ## Bounded ranges give a bounded factor

Idea. Each range's term in the exponent is at most `L ^ (b i + 1) / (b i + 1)!`
divided by `v`. The stopping points are distinct, so these are distinct terms
of the series for `e ^ L`, whose partial sums are at most `e ^ L`. -/

/-- **Routine.** For `L ≥ 0` and distinct `b i`, the terms `L^(b i + 1)/(b i + 1)!` are distinct
terms of the series for `e^L`, so their sum is at most `e^L`. -/
private theorem sum_pow_div_factorial_le_exp {I : Finset ℕ} {b : ℕ → ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hinj : Set.InjOn b I) :
    ∑ i ∈ I, L ^ (b i + 1) / ((b i + 1).factorial : ℝ) ≤ Real.exp L := by
  -- Re-index by k = b + 1, using that the stopping points are different,
  have himg : ∑ i ∈ I, L ^ (b i + 1) / ((b i + 1).factorial : ℝ) =
      ∑ k ∈ I.image (fun i => b i + 1), L ^ k / (k.factorial : ℝ) := by
    rw [Finset.sum_image]
    intro i hi j hj hij
    exact hinj hi hj (by simpa using hij)
  rw [himg]
  -- so the sum is at most a partial sum of the series,
  have hM : I.image (fun i => b i + 1) ⊆
      Finset.range ((I.image (fun i => b i + 1)).sup id + 1) :=
    fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  calc ∑ k ∈ I.image (fun i => b i + 1), L ^ k / (k.factorial : ℝ)
      ≤ ∑ k ∈ Finset.range ((I.image (fun i => b i + 1)).sup id + 1),
          L ^ k / (k.factorial : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hM
          (fun k _ _ => div_nonneg (pow_nonneg hL _) (Nat.cast_nonneg _))
    -- which is at most e^L.
    _ ≤ Real.exp L := Real.sum_le_exp_of_nonneg hL _

/-- The claim `brun_hooley_order`, from `brun_hooley_bound_exp`. -/
theorem brun_hooley_order_step (hexp : brun_hooley_bound_exp) : brun_hooley_order := by
  intro I P b S val X g L v hb hinj hX hg hLs hv hvV
  -- The exponential form of the bound.
  have h := hexp I P b S val X g hb hX hg
  -- The full survival product is not negative.
  have hVpos : 0 ≤ ∏ i ∈ I, ∏ q ∈ P i, (1 - g q) :=
    Finset.prod_nonneg (fun i hi => Finset.prod_nonneg (fun q hq => by linarith [(hg i hi q hq).2]))
  -- Each range's term E/V is at most (L^(b+1)/(b+1)!)/v:
  have hterm : ∀ i ∈ I, ((∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ)) /
      ∏ q ∈ P i, (1 - g q) ≤ (L ^ (b i + 1) / ((b i + 1).factorial : ℝ)) / v := by
    intro i hi
    -- the total share is between 0 and L, so its power is at most L^(b+1);
    have hs : 0 ≤ ∑ q ∈ P i, g q := Finset.sum_nonneg (fun q hq => (hg i hi q hq).1)
    have hf : (0 : ℝ) < ((b i + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hE0 : 0 ≤ (∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ) :=
      div_nonneg (pow_nonneg hs _) hf.le
    have h1 : (∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ) ≤
        L ^ (b i + 1) / ((b i + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hs (hLs i hi) _) hf.le
    -- and dividing by V ≥ v is at most dividing by v.
    calc ((∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ)) / ∏ q ∈ P i, (1 - g q)
        ≤ ((∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ)) / v :=
          div_le_div_of_nonneg_left hE0 hv (hvV i hi)
      _ ≤ (L ^ (b i + 1) / ((b i + 1).factorial : ℝ)) / v := div_le_div_of_nonneg_right h1 hv.le
  -- Different stopping points give different terms of the series for e^L.
  have hsum : ∑ i ∈ I, L ^ (b i + 1) / ((b i + 1).factorial : ℝ) ≤ Real.exp L := by
    rcases I.eq_empty_or_nonempty with hI | ⟨i, hi⟩
    -- (with no ranges the sum is 0;
    · rw [hI, Finset.sum_empty]
      exact (Real.exp_pos L).le
    -- otherwise L is at least one range's total share, so L ≥ 0.)
    · exact sum_pow_div_factorial_le_exp
        (le_trans (Finset.sum_nonneg fun q hq => (hg i hi q hq).1) (hLs i hi)) hinj
  -- So the whole exponent is at most e^L / v,
  have hexpo : ∑ i ∈ I, ((∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ)) /
      ∏ q ∈ P i, (1 - g q) ≤ Real.exp L / v := by
    calc ∑ i ∈ I, ((∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ)) /
          ∏ q ∈ P i, (1 - g q)
        ≤ ∑ i ∈ I, (L ^ (b i + 1) / ((b i + 1).factorial : ℝ)) / v := Finset.sum_le_sum hterm
      _ = (∑ i ∈ I, L ^ (b i + 1) / ((b i + 1).factorial : ℝ)) / v := by rw [Finset.sum_div]
      _ ≤ Real.exp L / v := div_le_div_of_nonneg_right hsum hv.le
  -- and the exponential is increasing.
  have hmono : X * (∏ i ∈ I, ∏ q ∈ P i, (1 - g q)) *
        Real.exp (∑ i ∈ I, ((∑ q ∈ P i, g q) ^ (b i + 1) / ((b i + 1).factorial : ℝ)) /
          ∏ q ∈ P i, (1 - g q)) ≤
      X * (∏ i ∈ I, ∏ q ∈ P i, (1 - g q)) * Real.exp (Real.exp L / v) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexpo) (mul_nonneg hX hVpos)
  linarith

/-- The claim `choice_product_le`. -/
theorem choice_product_le_holds : choice_product_le := by
  intro I P b y hy hP c hc
  -- Unpack the choice: one set of at most b_i wheels from each range.
  rw [Finset.mem_pi] at hc
  -- Compare factor by factor:
  calc ∏ x ∈ I.attach, ∏ q ∈ c x.1 x.2, q ≤ ∏ x ∈ I.attach, y x.1 ^ b x.1 := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        intro x _
        have hcx := hc x.1 x.2
        unfold small_sets at hcx
        rw [Finset.mem_filter, Finset.mem_powerset] at hcx
        -- a set of wheels each at most y_i has product at most y_i^(size),
        calc ∏ q ∈ c x.1 x.2, q ≤ y x.1 ^ (c x.1 x.2).card :=
              Finset.prod_le_pow_card _ _ _ (fun q hq => hP x.1 x.2 q (hcx.1 hq))
          -- and its size is at most b_i.
          _ ≤ y x.1 ^ b x.1 := Nat.pow_le_pow_right (hy x.1 x.2) hcx.2
    -- Re-index the product over the ranges.
    _ = ∏ i ∈ I, y i ^ b i := Finset.prod_attach I (fun i => y i ^ b i)

#print axioms RNS.BrunHooley.brun_hooley_order_step
#print axioms RNS.BrunHooley.choice_product_le_holds

end RNS.BrunHooley
