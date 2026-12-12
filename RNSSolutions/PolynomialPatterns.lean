/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.PolynomialPatterns.Conclusions
import Mathlib

/-!
# Proofs for PolynomialPatterns

Imports claims only, never other nodes' proofs. Rests on no other node.

Idea. The finite check: carry a polynomial to the remainders on division by
the wheel. Because no prime divides all its coefficients, it does not become
zero there, so it has at most its degree in roots; a blocked position is a
root of one of the polynomials, and different positions below the wheel give
different remainders. So a wheel larger than the total degree has a free
position.

The square plus one: degree 2, so only the wheel 2 needs checking, where only
the position 1 is blocked (1 squared plus 1 is even, 0 squared plus 1 is not).

Landau: half a positive constant times `x` over its logarithm grows without
limit, a count asymptotic to it does too, but finitely many such primes would
cap the count.
-/

namespace RNS.PolynomialPatterns

open Polynomial Filter Topology Asymptotics

open Classical in
/-- **Key.**

One polynomial blocks at most its degree in positions on a prime wheel. -/
private theorem blocked_one_le (f : ℤ[X]) (p : ℕ) (hp : p.Prime) (hf : coeffs_coprime f) :
    ((Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ f.eval (r : ℤ))).card ≤ f.natDegree := by
  -- Positions on the wheel form a field.
  haveI := Fact.mk hp
  -- The polynomial does not vanish on the wheel:
  have hg : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro h0
    -- some coefficient is not a multiple of p,
    obtain ⟨i, hi⟩ := hf p hp
    apply hi
    -- and a zero polynomial would have that coefficient 0 on the wheel.
    have h1 : (f.map (Int.castRingHom (ZMod p))).coeff i = 0 := by rw [h0, coeff_zero]
    rw [coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact h1
  -- Chain:
  calc ((Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ f.eval (r : ℤ))).card
      -- the blocked positions are roots of the polynomial on the wheel (one-for-one, since they are
      -- below p),
      ≤ (f.map (Int.castRingHom (ZMod p))).roots.toFinset.card := by
        apply Finset.card_le_card_of_injOn (fun r : ℕ => (r : ZMod p))
        · intro r hr
          rw [Finset.mem_coe, Finset.mem_filter] at hr
          show (r : ZMod p) ∈ ((f.map (Int.castRingHom (ZMod p))).roots.toFinset : Set (ZMod p))
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg, IsRoot.def,
            eval_natCast_map, eq_intCast]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr.2
        · intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
          have h := congrArg ZMod.val hab
          simp only [ZMod.val_natCast] at h
          rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at h
    -- the number of distinct roots is at most the number counted with repetition,
    _ ≤ Multiset.card (f.map (Int.castRingHom (ZMod p))).roots := Multiset.toFinset_card_le _
    -- which is at most the degree on the wheel,
    _ ≤ (f.map (Int.castRingHom (ZMod p))).natDegree := card_roots' _
    -- which is at most the degree.
    _ ≤ f.natDegree := natDegree_map_le

open Classical in
/-- The claim `poly_admissible_iff`. -/
theorem poly_admissible_iff_holds : poly_admissible_iff := by
  intro F hF
  -- Two directions.
  constructor
  -- Admissible means every wheel keeps a free position, so certainly the small ones.
  · intro h p hp _
    exact h p hp
  -- Conversely, suppose the small wheels keep a free position; take any prime wheel.
  · intro h p hp
    -- A small wheel is covered by the hypothesis.
    by_cases hle : p ≤ ∑ f ∈ F, f.natDegree
    · exact h p hp hle
    -- A large wheel (bigger than the total degree):
    · calc (poly_blocked F p).card
          -- the blocked positions are the union of each polynomial's blocked positions,
          ≤ (F.biUnion (fun f => (Finset.range p).filter
              (fun r : ℕ => (p : ℤ) ∣ f.eval (r : ℤ)))).card := by
            apply Finset.card_le_card
            intro r hr
            unfold poly_blocked at hr
            rw [Finset.mem_filter] at hr
            obtain ⟨hr1, f, hfF, hdvd⟩ := hr
            exact Finset.mem_biUnion.mpr ⟨f, hfF, Finset.mem_filter.mpr ⟨hr1, hdvd⟩⟩
        -- whose size is at most the sum of their sizes,
        _ ≤ ∑ f ∈ F, ((Finset.range p).filter (fun r : ℕ => (p : ℤ) ∣ f.eval (r : ℤ))).card :=
            Finset.card_biUnion_le
        -- each at most that polynomial's degree,
        _ ≤ ∑ f ∈ F, f.natDegree :=
            Finset.sum_le_sum (fun f hf => blocked_one_le f p hp (hF f hf))
        -- and the total degree is less than the wheel.
        _ < p := by omega

/-- The claim `sq_add_one_admissible`. -/
theorem sq_add_one_admissible_holds : sq_add_one_admissible := by
  -- The coefficients of n² + 1 share no prime: the constant coefficient is 1.
  have hcop : ∀ f ∈ ({X ^ 2 + 1} : Finset ℤ[X]), coeffs_coprime f := by
    intro f hf
    rw [Finset.mem_singleton] at hf
    subst hf
    intro p hp
    refine ⟨0, ?_⟩
    have h0 : (X ^ 2 + 1 : ℤ[X]).coeff 0 = 1 := by simp
    rw [h0]
    intro hd
    have hd' : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using hd
    have h1 : p = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd')
    exact hp.one_lt.ne' h1
  -- So only wheels up to degree 2 need checking.
  unfold sq_add_one_admissible
  rw [poly_admissible_iff_holds _ hcop]
  intro p hp hle
  -- The degree of n² + 1 is 2.
  have hdeg : ∑ f ∈ ({X ^ 2 + 1} : Finset ℤ[X]), f.natDegree = 2 := by
    rw [Finset.sum_singleton, ← C_1, natDegree_X_pow_add_C]
  rw [hdeg] at hle
  -- Check p = 0, 1, 2; only 2 is prime.
  interval_cases p
  · exact absurd hp Nat.not_prime_zero
  · exact absurd hp Nat.not_prime_one
  -- On the wheel 2, only the position 1 is blocked (0² + 1 = 1 is odd, 1² + 1 = 2 is even),
  · have hsub : poly_blocked {X ^ 2 + 1} 2 ⊆ {1} := by
      intro r hr
      unfold poly_blocked at hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨hr2, f, hf, hd⟩ := hr
      rw [Finset.mem_singleton] at hf
      subst hf
      rw [Finset.mem_singleton]
      interval_cases r
      · norm_num at hd
      · rfl
    -- so one position is blocked, fewer than 2.
    calc (poly_blocked {X ^ 2 + 1} 2).card ≤ ({1} : Finset ℕ).card := Finset.card_le_card hsub
      _ < 2 := by decide

/-- **Routine.** N over log N grows without bound. -/
private theorem tendsto_natCast_div_log_atTop :
    Tendsto (fun N : ℕ => (N : ℝ) / Real.log N) atTop atTop := by
  -- First for real numbers:
  have hreal : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    -- log x / x tends to 0,
    have hz : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using h
    -- and is positive from 1 on,
    have hpos : ∀ᶠ x : ℝ in atTop, Real.log x / x ∈ Set.Ioi (0 : ℝ) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hlog : 0 < Real.log x := Real.log_pos hx
      have hxpos : 0 < x := lt_trans one_pos hx
      exact Set.mem_Ioi.mpr (by positivity)
    -- so it tends to 0 from above,
    have hnW : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hz, hpos⟩
    -- and its reciprocal x / log x tends to infinity.
    have hinv := tendsto_inv_nhdsGT_zero.comp hnW
    have heq : ((fun y : ℝ => y⁻¹) ∘ fun x : ℝ => Real.log x / x) = fun x : ℝ => x / Real.log x := by
      funext x
      rw [Function.comp_apply, inv_div]
    rwa [heq] at hinv
  -- Restrict to whole numbers.
  exact hreal.comp tendsto_natCast_atTop_atTop

/-- The claim `landau_of_bateman_horn`. -/
theorem landau_of_bateman_horn_holds : landau_of_bateman_horn := by
  -- Take the positive constant C and the Bateman-Horn prediction.
  rintro ⟨C, hC, hlim⟩ hBH
  -- The prediction says the count of primes n² + 1 grows like C/2 × x / log x.
  have hequiv := hBH C hlim
  -- That main term grows without bound,
  have hmain : Tendsto (fun x : ℕ => C / 2 * (x : ℝ) / Real.log x) atTop atTop := by
    have h := tendsto_natCast_div_log_atTop.const_mul_atTop (show (0 : ℝ) < C / 2 by positivity)
    simpa only [mul_div_assoc] using h
  -- so the count does too.
  have hcount : Tendsto (fun x : ℕ => (sq_add_one_count x : ℝ)) atTop atTop :=
    hequiv.symm.tendsto_atTop hmain
  -- Suppose only finitely many such primes existed.
  by_contra hfin
  rw [Set.not_infinite] at hfin
  -- The count eventually passes (their number) + 1.
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (tendsto_atTop.mp hcount ((hfin.toFinset.card : ℝ) + 1))
  have h1 := hB B le_rfl
  -- But the count can never exceed their number.
  have hbound : sq_add_one_count B ≤ hfin.toFinset.card := by
    unfold sq_add_one_count
    apply Finset.card_le_card
    intro n hn
    rw [Finset.mem_filter] at hn
    exact hfin.mem_toFinset.mpr hn.2
  have h2 : (sq_add_one_count B : ℝ) ≤ (hfin.toFinset.card : ℝ) := by exact_mod_cast hbound
  -- Contradiction.
  linarith

#print axioms RNS.PolynomialPatterns.poly_admissible_iff_holds
#print axioms RNS.PolynomialPatterns.sq_add_one_admissible_holds
#print axioms RNS.PolynomialPatterns.landau_of_bateman_horn_holds

end RNS.PolynomialPatterns
