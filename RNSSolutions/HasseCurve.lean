/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.HasseCurve.Conclusions
import RNSNetwork.Nodes.StepanovWeil.Conclusions
import RNSNetwork.Nodes.QuadraticCharSum.Conclusions
import RNSSolutions.Shared.QuadraticCharFacts

/-!
# Proofs for HasseCurve

Shifted by one, the product of three consecutive positions is y³ − y, Jacobsthal's sum with
twist 1, an odd function of y. When the wheel size leaves remainder 3 on dividing by 4, −1 is not
a square, so the character sum of an odd function is 0 (Mathlib's
`quadraticChar_sum_comp_eq_zero_of_odd`). Mathlib's `quadraticChar_card_sqrts_comp` then counts
the points: the character sum plus the wheel size.

Hasse's bound follows from Jacobsthal's sums: the twists by squares carry the untwisted sum
(wheel − 1) times, and at most twice the second moment, which the two-offset sums of
`QuadraticCharSum` evaluate. It also follows from Weil's bound for patterns
(`StepanovWeil.weil_pattern_bound`), whose pattern 0, 1, 2 sits on three different positions of
every wheel from 3 on. On the wheel 2 the product x(x + 1)(x + 2) is always 0.

The Jacobsthal sums are defined on prime wheels, and the second moment rests on the
`QuadraticCharSum` claims for prime wheels; the field-level facts are the shared lemmas of
`RNSSolutions/Shared/QuadraticCharFacts.lean`.
-/

namespace RNS.HasseCurve

open Finset RNS.QuadraticCharFacts

/-- **Routine.** Shifted by one, the character sum of three consecutive positions is Jacobsthal's
sum with twist 1. -/
theorem sum_three_consecutive_eq_jacobsthal_one (p : ℕ) [Fact p.Prime] :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x + 1) * (x + 2)) = jacobsthal_sum p 1 := by
  unfold jacobsthal_sum
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun x => ?_)
  simp only [Equiv.coe_addRight]
  congr 1
  ring

/-- The claim `three_consecutive_sum_zero`. -/
theorem three_consecutive_sum_zero_holds : three_consecutive_sum_zero := by
  -- Take such a wheel.
  intro p _ hp4
  -- −1 is not a square on it (the wheel size is 3 more than a multiple of 4).
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
    omega
  -- The sum is Jacobsthal's sum with twist 1, the character sum of the odd function y³ − y,
  rw [sum_three_consecutive_eq_jacobsthal_one]
  unfold jacobsthal_sum
  -- so it is 0 (each term cancels against its mirror).
  exact quadraticChar_sum_comp_eq_zero_of_odd hns (f := fun y => y ^ 3 - 1 * y)
    (fun a => by
      show (-a) ^ 3 - 1 * -a = -(a ^ 3 - 1 * a)
      ring)

/-- The claim `three_consecutive_point_count`, from the claim above. -/
theorem three_consecutive_point_count_step (h : three_consecutive_sum_zero) :
    three_consecutive_point_count := by
  -- Take such a wheel; its characteristic is not 2.
  intro p _ hp4
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  -- Mathlib counts the points as the character sum plus the wheel size; the sum is 0.
  have key : ((univ.filter (fun q : ZMod p × ZMod p =>
      q.2 ^ 2 = q.1 * (q.1 + 1) * (q.1 + 2))).card : ℤ) = p := by
    have hc := quadraticChar_card_sqrts_comp hp2 (fun x : ZMod p => x * (x + 1) * (x + 2))
    rw [h p hp4, zero_add, ZMod.card] at hc
    first
      | exact hc
      | simpa using hc
  exact_mod_cast key

/-- **Routine.** On the wheel 2, x(x + 1)(x + 2) is always 0. -/
theorem three_consecutive_mul_two (x : ZMod 2) : x * (x + 1) * (x + 2) = 0 := by
  revert x
  decide

/-- **Routine.** On the wheel 2 the character sum is 0, so Hasse's bound holds. -/
theorem hasse_bound_two [Fact (Nat.Prime 2)] :
    (∑ x : ZMod 2, quadraticChar (ZMod 2) (x * (x + 1) * (x + 2))) ^ 2 ≤ 4 * ((2 : ℕ) : ℤ) := by
  simp only [three_consecutive_mul_two, MulChar.map_zero, Finset.sum_const_zero]
  norm_num

/-- The claim `hasse_bound`, from the cited Weil bound for patterns
(`StepanovWeil.weil_pattern_bound`). -/
theorem hasse_bound_step (h : RNS.StepanovWeil.weil_pattern_bound) : hasse_bound := by
  -- The wheel 2 directly; otherwise take an odd prime wheel.
  intro p _
  rcases eq_or_ne p 2 with rfl | hp2
  · exact hasse_bound_two
  -- It is at least 3.
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  -- The pattern {0, 1, 2} covers three different positions.
  have hw : w ({0, 1, 2} : Finset ℕ) p = ({0, 1, 2} : Finset ℕ).card := by
    unfold w
    have himg : ({0, 1, 2} : Finset ℕ).image (fun t => t % p) = {0, 1, 2} := by
      simp [Finset.image_insert, Nat.mod_eq_of_lt (by omega : 1 < p),
        Nat.mod_eq_of_lt (by omega : 2 < p)]
    rw [himg]
  -- Weil's bound for that pattern.
  have hb := h p hp2 {0, 1, 2} (by decide) hw
  -- The product over the pattern is x(x + 1)(x + 2).
  have hprod : ∀ x : ZMod p, ∏ t ∈ ({0, 1, 2} : Finset ℕ), (x + (t : ZMod p)) =
      x * (x + 1) * (x + 2) := by
    intro x
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
    push_cast
    ring
  -- Substitute.
  simp only [hprod] at hb
  -- The pattern has 3 offsets, so the bound is (3 − 1)² × wheel = 4 × wheel.
  have hc : ((({0, 1, 2} : Finset ℕ).card : ℕ) : ℤ) = 3 := by decide
  rw [hc] at hb
  linarith

end RNS.HasseCurve

#print axioms RNS.HasseCurve.three_consecutive_sum_zero_holds
#print axioms RNS.HasseCurve.three_consecutive_point_count_step
#print axioms RNS.HasseCurve.hasse_bound_step

/-! ## Hasse's bound from Jacobsthal's sums

The twist by a square comes from turning the wheel by the nonzero factor. For
the second moment, the square of a twisted sum is a double sum over two
positions; summing over the twist first gives, for each pair, the two-offset
sum of `QuadraticCharSum` at the offsets minus their squares: −1 unless the
squares agree, the wheel size minus 1 when they do. The −1 part adds up to the
square of a full character sum, 0; the other part counts each nonzero position
with itself and with its negative. For the bound, each nonzero square is hit by
two positions, so the twists by squares carry at most twice the second moment,
and each of them has the same square as the untwisted sum. -/

namespace RNS.HasseCurve

open Finset RNS.QuadraticCharFacts

/-- The claim `jacobsthal_twist`. -/
theorem jacobsthal_twist_holds : jacobsthal_twist := by
  -- Take a wheel, a twist n and a nonzero t.
  intro p _ n t ht
  unfold jacobsthal_sum
  rw [Finset.mul_sum]
  -- Substitute y ↦ t y in the sum.
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ t ht) _ _ (fun y => ?_)
  simp only [Equiv.mulLeft₀_apply]
  -- (t y)³ − n t² (t y) = t² × t × (y³ − n y), and the character of t² is 1.
  rw [show (t * y) ^ 3 - n * t ^ 2 * (t * y) = t ^ 2 * (t * (y ^ 3 - n * y)) by ring,
    map_mul (quadraticChar (ZMod p)) (t ^ 2) (t * (y ^ 3 - n * y)), quadraticChar_sq_one' ht,
    one_mul, map_mul]

/-- **Step.** The character of (u − n)(v − n), summed over n, is the wheel size minus 1 when
u = v and −1 otherwise (the two-offset sums of `QuadraticCharSum`). -/
theorem quadraticChar_sum_sub_mul_sub (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (h1 : RNS.QuadraticCharSum.pair_char_sum_distinct)
    (h2 : RNS.QuadraticCharSum.pair_char_sum_equal) (u v : ZMod p) :
    ∑ n : ZMod p, quadraticChar (ZMod p) ((u - n) * (v - n)) =
      if u = v then (p : ℤ) - 1 else -1 := by
  -- Rewrite (u − n)(v − n) as (n − u)(n − v).
  have e : ∀ n : ZMod p, (u - n) * (v - n) = (n + -u) * (n + -v) := fun n => by ring
  simp_rw [e]
  -- Equal or different offsets.
  split_ifs with huv
  -- Equal: the two-offset sum with one offset is wheel − 1.
  · rw [huv]
    exact h2 p (-v)
  -- Different: it is −1.
  · exact h1 p hp2 (-u) (-v) (fun h => huv (neg_injective h))

/-- **Step.** For each position x, the positions y with the same square contribute
wheel × χ(x) χ(y); together that is wheel × (1 + χ(−1)), except at x = 0, where only y = 0 is
left and it contributes 0. -/
theorem sum_ite_sq_eq_sq (p : ℕ) [Fact p.Prime] (hF : ringChar (ZMod p) ≠ 2) (x : ZMod p) :
    ∑ y : ZMod p, (if x ^ 2 = y ^ 2 then
      (p : ℤ) * (quadraticChar (ZMod p) x * quadraticChar (ZMod p) y) else 0) =
    (p : ℤ) * (1 + quadraticChar (ZMod p) (-1)) -
      (if x = 0 then (p : ℤ) * (1 + quadraticChar (ZMod p) (-1)) else 0) := by
  rw [← Finset.sum_filter]
  -- at x = 0 only y = 0, which contributes 0;
  by_cases hx : x = 0
  · subst hx
    simp
  -- otherwise y = x or y = −x,
  · simp only [hx, ↓reduceIte, sub_zero]
    have hfil : (univ.filter (fun y : ZMod p => x ^ 2 = y ^ 2)) = {x, -x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
        · left
          exact h.symm
        · right
          rw [h, neg_neg]
      · rintro (h | h) <;> subst h <;> ring
    -- which are different (the characteristic is not 2),
    have hne : x ≠ -x := fun h => hx ((Ring.eq_self_iff_eq_zero_of_char_ne_two hF).mp h.symm)
    rw [hfil, Finset.sum_pair hne]
    -- and χ(x)² = 1,
    have hxx : quadraticChar (ZMod p) x * quadraticChar (ZMod p) x = 1 := by
      rw [← sq]
      exact quadraticChar_sq_one hx
    -- χ(−x) = χ(−1) χ(x).
    have hneg : quadraticChar (ZMod p) (-x) =
        quadraticChar (ZMod p) (-1) * quadraticChar (ZMod p) x := by
      rw [← map_mul, neg_one_mul]
    rw [hneg]
    linear_combination (p : ℤ) * (1 + quadraticChar (ZMod p) (-1)) * hxx

/-- The claim `jacobsthal_second_moment`, from the two QuadraticCharSum claims. -/
theorem jacobsthal_second_moment_step (h1 : RNS.QuadraticCharSum.pair_char_sum_distinct)
    (h2 : RNS.QuadraticCharSum.pair_char_sum_equal) : jacobsthal_second_moment := by
  -- Take an odd prime wheel.
  intro p _ hp2
  -- Its characteristic is not 2.
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  -- Square each twisted sum: a double sum over x, y of χ(x) χ(y) χ((x² − n)(y² − n)).
  have hsq : ∀ n : ZMod p, jacobsthal_sum p n ^ 2 = ∑ x : ZMod p, ∑ y : ZMod p,
      quadraticChar (ZMod p) x * quadraticChar (ZMod p) y *
        quadraticChar (ZMod p) ((x ^ 2 - n) * (y ^ 2 - n)) := by
    intro n
    unfold jacobsthal_sum
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [quadraticChar_pow_three_sub_mul, quadraticChar_pow_three_sub_mul, map_mul]
    ring
  -- Use that for every twist,
  simp_rw [hsq]
  -- and move the sum over twists inside.
  refine (sum_comm_three _).trans ?_
  -- Summing over twists gives χ(x) χ(y) × (wheel − 1 if x² = y², else −1).
  have hC : ∀ x y : ZMod p, ∑ n : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) y *
      quadraticChar (ZMod p) ((x ^ 2 - n) * (y ^ 2 - n)) =
      quadraticChar (ZMod p) x * quadraticChar (ZMod p) y *
        (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1) := by
    intro x y
    rw [← Finset.mul_sum, quadraticChar_sum_sub_mul_sub p hp2 h1 h2]
  simp_rw [hC]
  -- Split that into −χ(x) χ(y) plus (wheel × χ(x) χ(y) when x² = y²).
  have hD : ∀ x y : ZMod p, quadraticChar (ZMod p) x * quadraticChar (ZMod p) y *
      (if x ^ 2 = y ^ 2 then (p : ℤ) - 1 else -1) =
      -(quadraticChar (ZMod p) x * quadraticChar (ZMod p) y) +
        (if x ^ 2 = y ^ 2 then (p : ℤ) * (quadraticChar (ZMod p) x * quadraticChar (ZMod p) y)
          else 0) := by
    intro x y
    split_ifs <;> ring
  -- The −χ(x) χ(y) parts add up to (sum of χ)² = 0.
  have hz : ∑ x : ZMod p, ∑ y : ZMod p,
      quadraticChar (ZMod p) x * quadraticChar (ZMod p) y = 0 := by
    rw [← Finset.sum_mul_sum, quadraticChar_sum_zero hF, zero_mul]
  simp_rw [hD, Finset.sum_add_distrib, Finset.sum_neg_distrib, hz, neg_zero, zero_add]
  -- For each x, the y with y² = x² contribute wheel × (1 + χ(−1)), except at x = 0.
  have hE := sum_ite_sq_eq_sq p hF
  -- Add over x: wheel × wheel × (1 + χ(−1)) minus the x = 0 term.
  rw [Finset.sum_congr rfl fun x _ => hE x, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
  ring

/-- **Step.** Each nonzero twist by a square gives the same square as the untwisted sum, and the
zero twist a square that is not negative, so the untwisted square, (wheel − 1) times, is at most
the sum over all twists by squares. -/
theorem jacobsthal_one_sq_mul_le (ht : jacobsthal_twist) (p : ℕ) [Fact p.Prime] :
    ((p : ℤ) - 1) * jacobsthal_sum p 1 ^ 2 ≤ ∑ t : ZMod p, jacobsthal_sum p (t ^ 2) ^ 2 := by
  have hterm : ∀ t : ZMod p, (jacobsthal_sum p 1 ^ 2 -
      if t = 0 then jacobsthal_sum p 1 ^ 2 else 0) ≤ jacobsthal_sum p (t ^ 2) ^ 2 := by
    intro t
    by_cases h0 : t = 0
    · simp only [h0, ↓reduceIte, sub_self]
      positivity
    · simp only [h0, ↓reduceIte, sub_zero]
      have htw := ht p 1 t h0
      rw [one_mul] at htw
      simp only [htw, mul_pow, quadraticChar_sq_one h0, one_mul, le_refl]
  calc ((p : ℤ) - 1) * jacobsthal_sum p 1 ^ 2 =
      ∑ t : ZMod p, (jacobsthal_sum p 1 ^ 2 - if t = 0 then jacobsthal_sum p 1 ^ 2 else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
        ring
    _ ≤ _ := Finset.sum_le_sum fun t _ => hterm t

/-- **Step.** Each position has at most two square roots, so the twists by squares carry at most
twice the full second moment. -/
theorem sum_jacobsthal_sq_twist_le (p : ℕ) [Fact p.Prime] (hF : ringChar (ZMod p) ≠ 2) :
    ∑ t : ZMod p, jacobsthal_sum p (t ^ 2) ^ 2 ≤ 2 * ∑ n : ZMod p, jacobsthal_sum p n ^ 2 := by
  rw [sum_sq_fiber (fun n => jacobsthal_sum p n ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [card_sqrts_eq hF n]
  have hnn : 0 ≤ jacobsthal_sum p n ^ 2 := by positivity
  rcases quadraticChar_isQuadratic (ZMod p) n with h | h | h <;> rw [h] <;> linarith

/-- The claim `hasse_bound`, from `jacobsthal_twist` and `jacobsthal_second_moment` (the designated
route, with no input from Weil). -/
theorem hasse_bound_of_moment_step (ht : jacobsthal_twist) (hm : jacobsthal_second_moment) :
    hasse_bound := by
  -- The wheel 2 directly; otherwise take an odd prime wheel.
  intro p _
  rcases eq_or_ne p 2 with rfl | hp2
  · exact hasse_bound_two
  have hF : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  -- The sum for x(x + 1)(x + 2) is Jacobsthal's sum with twist 1.
  rw [sum_three_consecutive_eq_jacobsthal_one]
  -- The second moment formula.
  have hmom := hm p hp2
  -- χ(−1) ≤ 1.
  have hc : quadraticChar (ZMod p) (-1) ≤ 1 := by
    rcases quadraticChar_isQuadratic (ZMod p) (-1) with h | h | h <;> rw [h] <;> norm_num
  -- wheel − 1 is positive,
  have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  -- and the wheel is not negative.
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := by positivity
  -- So 2 × the moment ≤ (wheel − 1) × 4 × wheel.
  have h3 : 2 * ((p : ℤ) * ((p : ℤ) - 1) * (1 + quadraticChar (ZMod p) (-1))) ≤
      ((p : ℤ) - 1) * (4 * (p : ℤ)) := by
    nlinarith [mul_nonneg (mul_nonneg hp0 hp1.le) (sub_nonneg.mpr hc)]
  -- Chain the bounds,
  have key : ((p : ℤ) - 1) * jacobsthal_sum p 1 ^ 2 ≤ ((p : ℤ) - 1) * (4 * (p : ℤ)) := by
    calc ((p : ℤ) - 1) * jacobsthal_sum p 1 ^ 2 ≤ ∑ t : ZMod p, jacobsthal_sum p (t ^ 2) ^ 2 :=
          jacobsthal_one_sq_mul_le ht p
      _ ≤ 2 * ∑ n : ZMod p, jacobsthal_sum p n ^ 2 := sum_jacobsthal_sq_twist_le p hF
      _ = 2 * ((p : ℤ) * ((p : ℤ) - 1) * (1 + quadraticChar (ZMod p) (-1))) := by rw [hmom]
      _ ≤ _ := h3
  -- and cancel the positive (wheel − 1).
  exact le_of_mul_le_mul_left key hp1

end RNS.HasseCurve

#print axioms RNS.HasseCurve.jacobsthal_twist_holds
#print axioms RNS.HasseCurve.jacobsthal_second_moment_step
#print axioms RNS.HasseCurve.hasse_bound_of_moment_step
