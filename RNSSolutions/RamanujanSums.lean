/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.RamanujanSums.Conclusions
import Mathlib.Algebra.BigOperators.Associated    -- `Finset.prod_primes_dvd`
import Mathlib.Algebra.Field.GeomSum              -- `geom_sum_eq`
import Mathlib.Algebra.BigOperators.Ring.Finset   -- `Finset.prod_add`, `Finset.sum_mul`
import Mathlib.Algebra.BigOperators.Intervals     -- `Finset.sum_Ico_eq_sum_range`
import Mathlib.Tactic.Ring

/-!
# Proofs for RamanujanSums

Built clean by the GitHub Actions build on 2026-11-05.

Imports claims only, never other nodes' proofs. Rests on no other node; the
first three helper lemmas repeat ones in `RNSSolutions/Sawtooth.lean`, with
complex numbers in place of integers.

Idea. Surviving every wheel, as a number 1 or 0, is a signed count over the
choices of wheels (Legendre). So the sum is a signed sum, over the choices,
of the turned multiples of the chosen wheels' product. The multiples of that
product, turned, go round a smaller circle whose size is the product of the
other wheels; going once round it adds up to its size if it divides the
frequency and to 0 otherwise. Multiplying out the wheel product gives the
same signed sum.
-/

namespace RNS.RamanujanSums

/-- **Routine.**

For distinct primes, being a multiple of every one of them is the same as
being a multiple of their product. -/
private theorem prod_dvd_iff {S : Finset Nat} (hS : ∀ q ∈ S, q.Prime) (n : Nat) :
    S.prod id ∣ n ↔ ∀ q ∈ S, q ∣ n := by
  -- Two directions.
  constructor
  -- If the product divides n, each wheel does.
  · intro h q hq
    exact (Finset.dvd_prod_of_mem id hq).trans h
  -- If each prime divides n, so does their product.
  · intro h
    exact Finset.prod_primes_dvd n (fun a ha => (hS a ha).prime) h

/-- **Key.**

Surviving every wheel, as a number (1 or 0), multiplied out over the
choices of wheels. -/
private theorem survives_expand (W : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (n : Nat) :
    (if ∀ q ∈ W, ¬ q ∣ n then (1 : ℂ) else 0)
      = ∑ S ∈ W.powerset, (-1 : ℂ) ^ S.card * (if S.prod id ∣ n then 1 else 0) := by
  -- Write "survives" as a product over the wheels of (1 if the wheel does not divide n, else 0),
  rw [← Finset.prod_boole (s := W) (p := fun q => ¬ q ∣ n) (M₀ := ℂ)]
  -- each factor being 1 − (1 if it divides n),
  have h1 : ∀ q ∈ W, (if ¬ q ∣ n then (1 : ℂ) else 0) = -(if q ∣ n then 1 else 0) + 1 := by
    intro q _
    split_ifs <;> simp_all
  -- and multiply out: one term per choice of wheels,
  rw [Finset.prod_congr rfl h1, Finset.prod_add]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  -- with sign (−1)^(number chosen) and value 1 exactly when their product divides n.
  have hS' : ∀ q ∈ S, q.Prime := fun q hq => hW q (Finset.mem_powerset.mp hS hq)
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_boole]
  congr 1
  simp only [prod_dvd_iff hS' n]

/-- **Routine.**

Dividing the cycle by the product of some of its wheels leaves the product
of the others. -/
private theorem complement_prod (W S : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (hS : S ⊆ W) :
    W.prod id / S.prod id = (W \ S).prod id := by
  -- The product of the chosen wheels is positive.
  have hpos : 0 < S.prod id :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hW q (hS hq)).ne_zero)
  -- The whole product is the others' product times the chosen product.
  rw [← Finset.prod_sdiff hS]
  exact Nat.mul_div_cancel _ hpos

/-- **Routine.**

Going once round a circle of size `m`: if `r` turned `m` times is back to
the start, the powers `r ^ 1, ..., r ^ m` add up to `m` when `r` is 1 and to 0
otherwise. -/
private theorem period_sum {r : ℂ} {m : Nat} (hr : r ^ m = 1) :
    ∑ j ∈ Finset.Icc 1 m, r ^ j = if r = 1 then (m : ℂ) else 0 := by
  -- Sum over 1 to m, written as a range starting at 0.
  have hIcc : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  -- Two cases.
  split_ifs with h1
  -- If r = 1, each term is 1 and there are m of them.
  · subst h1
    simp
  -- Otherwise the geometric sum of r^0 to r^(m−1) is (r^m − 1)/(r − 1) = 0,
  · have hg := geom_sum_eq h1 m
    rw [hr, sub_self, zero_div] at hg
    -- and the shifted sum r^1 to r^m is r times it, so also 0.
    calc ∑ k ∈ Finset.range m, r ^ (1 + k) = r * ∑ k ∈ Finset.range m, r ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_add, pow_one]
      _ = 0 := by rw [hg, mul_zero]

/-- **Step.**

The multiples of `d` in one cycle, turned by frequency `n`, add up to the
cycle length over `d` when that divides `n`, and to 0 otherwise. -/
private theorem multiples_root_sum (W : Finset Nat) (hW : ∀ q ∈ W, q.Prime) (d n : Nat)
    (hd : d ∣ W.prod id) :
    ∑ k ∈ Finset.Icc 1 (W.prod id), (if d ∣ k then (1 : ℂ) else 0) * cycle_root W ^ (k * n)
      = if W.prod id / d ∣ n then ((W.prod id / d : Nat) : ℂ) else 0 := by
  -- The cycle length is positive,
  have hP : 0 < W.prod id :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hW q hq).ne_zero)
  -- so is d,
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hP
  -- and the cycle is d × (cycle / d).
  have hPm : W.prod id = d * (W.prod id / d) := (Nat.mul_div_cancel' hd).symm
  -- The cycle root goes once round in exactly one cycle.
  have hζ : IsPrimitiveRoot (cycle_root W) (W.prod id) := by
    unfold cycle_root
    exact Complex.isPrimitiveRoot_exp _ hP.ne'
  -- Its d-th power goes once round in cycle / d steps.
  have hη : IsPrimitiveRoot (cycle_root W ^ d) (W.prod id / d) := hζ.pow_of_dvd hdpos.ne' hd
  -- The multiples of d up to the cycle are d × j for j from 1 to cycle / d.
  have hfilter : (Finset.Icc 1 (W.prod id)).filter (fun k => d ∣ k)
      = (Finset.Icc 1 (W.prod id / d)).image (fun j => d * j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with h | h
        · subst h
          simp at h1
        · exact h
      · rw [hPm] at h2
        exact Nat.le_of_mul_le_mul_left h2 hdpos
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hdpos (by omega), ?_⟩, ⟨j, rfl⟩⟩
      rw [hPm]
      exact Nat.mul_le_mul_left d h2
  -- Multiplying by d does not merge them.
  have hinj : Set.InjOn (fun j => d * j) ↑(Finset.Icc 1 (W.prod id / d)) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hdpos hab
  -- Keep only the multiples of d,
  simp only [ite_mul, one_mul, zero_mul]
  -- and re-index by j.
  rw [← Finset.sum_filter, hfilter, Finset.sum_image hinj]
  -- The turned root raised to (cycle / d) is 1.
  have hr : ((cycle_root W ^ d) ^ n) ^ (W.prod id / d) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow]
  -- So the sum is a sum of powers of that turned root,
  calc ∑ j ∈ Finset.Icc 1 (W.prod id / d), cycle_root W ^ (d * j * n)
      = ∑ j ∈ Finset.Icc 1 (W.prod id / d), ((cycle_root W ^ d) ^ n) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
    -- which is (cycle / d) if the turned root is 1 and 0 otherwise (lemma above),
    _ = if (cycle_root W ^ d) ^ n = 1 then ((W.prod id / d : Nat) : ℂ) else 0 := period_sum hr
    -- and the turned root is 1 exactly when (cycle / d) divides the frequency.
    _ = _ := by simp only [hη.pow_eq_one_iff_dvd]

/-- **The wheel product**, proved. -/
theorem ramanujan_wheel_product_holds : ramanujan_wheel_product := by
  -- Take prime wheels and a frequency n.
  intro W hW n
  unfold ramanujan_sum
  -- Write the sum over survivors as a sum over all positions times (1 if it survives, else 0).
  have hsurv : ∑ k ∈ survivors_upto W (W.prod id), cycle_root W ^ (k * n)
      = ∑ k ∈ Finset.Icc 1 (W.prod id),
          (if ∀ q ∈ W, ¬ q ∣ k then (1 : ℂ) else 0) * cycle_root W ^ (k * n) := by
    unfold survivors_upto
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  -- Expand each survival indicator over choices of wheels,
  rw [hsurv]
  simp only [survives_expand W hW, Finset.sum_mul]
  -- and swap the sums.
  rw [Finset.sum_comm]
  -- For each choice S, the positions divisible by its product contribute (sign) × (cycle / product
  -- of S, if that divides n):
  have hterm : ∀ S ∈ W.powerset,
      ∑ k ∈ Finset.Icc 1 (W.prod id),
          (-1 : ℂ) ^ S.card * (if S.prod id ∣ k then 1 else 0) * cycle_root W ^ (k * n)
        = (-1 : ℂ) ^ S.card
            * (if (W \ S).prod id ∣ n then (((W \ S).prod id : Nat) : ℂ) else 0) := by
    intro S hS
    have hsub := Finset.mem_powerset.mp hS
    -- the product of S divides the cycle,
    have hd : S.prod id ∣ W.prod id := Dvd.intro_left _ (Finset.prod_sdiff hsub)
    -- the lemma above gives the sum,
    have h := multiples_root_sum W hW (S.prod id) n hd
    -- and cycle / product of S is the product of the other wheels.
    rw [complement_prod W S hW hsub] at h
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [Finset.sum_congr rfl hterm]
  -- On the other side, write each factor as −1 + (q if q divides n, else 0),
  have hfactor : ∀ q ∈ W, (if q ∣ n then (q : ℂ) - 1 else -1)
      = (-1 : ℂ) + (if q ∣ n then (q : ℂ) else 0) := by
    intro q _
    split_ifs <;> ring
  -- and multiply out the product.
  rw [Finset.prod_congr rfl hfactor, Finset.prod_add]
  -- Match term by term:
  refine Finset.sum_congr rfl fun S _ => ?_
  -- the other wheels are prime;
  have hS' : ∀ q ∈ W \ S, q.Prime := fun q hq => hW q (Finset.mem_sdiff.mp hq).1
  rw [Finset.prod_const, Finset.prod_ite_zero]
  congr 1
  -- the term is the product of the others if all of them divide n, and 0 otherwise.
  by_cases h : ∀ q ∈ W \ S, q ∣ n
  · rw [if_pos h, if_pos ((prod_dvd_iff hS' n).mpr h), Nat.cast_prod]
    rfl
  · rw [if_neg h, if_neg (fun h' => h ((prod_dvd_iff hS' n).mp h'))]

end RNS.RamanujanSums

#print axioms RNS.RamanujanSums.ramanujan_wheel_product_holds
