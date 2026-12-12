/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.BigOperators.Intervals -- `Finset.sum_Icc_succ_top`
import Mathlib.Data.Nat.ModEq -- `Nat.add_div_le_div_add_div_add_one`
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import RNSNetwork.Nodes.Sawtooth.Conclusions
import RNSNetwork.Nodes.SpreadBounds.Conclusions

/-!
# Proofs for SpreadBounds

Imports claims only, never other nodes' proofs. `interval_spread_bound` is
proved as a step from `Sawtooth`'s `legendre_count`, and
`column_imbalance_bound` as a step from `Sawtooth`'s `column_legendre_count`,
each taken as a named hypothesis; `RNSSolutions/Assemble.lean` plugs in the
finished proofs.
-/

namespace RNS.SpreadBounds

open RNS.Sawtooth

/-- **Key.**

The multiples of a number in a stretch of length `L` number the length
divided by it (rounded down), or one more. -/
private theorem window_bounds (x L d : Nat) :
    ((L / d : Nat) : Int) ≤ (((x + L) / d : Nat) : Int) - ((x / d : Nat) : Int) ∧
      (((x + L) / d : Nat) : Int) - ((x / d : Nat) : Int) ≤ ((L / d : Nat) : Int) + 1 := by
  -- Rounding down twice loses at most what rounding down once does,
  have h1 : x / d + L / d ≤ (x + L) / d := Nat.div_add_div_le_add_div
  -- and gains at most 1.
  have h2 := Nat.add_div_le_div_add_div_add_one x L d
  -- Lower bound, moved into whole numbers with signs.
  constructor
  · have : ((x / d + L / d : Nat) : Int) ≤ (((x + L) / d : Nat) : Int) := by exact_mod_cast h1
    simp only [Nat.cast_add] at this
    linarith
  -- Upper bound, the same way.
  · have : (((x + L) / d : Nat) : Int) ≤ ((x / d + L / d + 1 : Nat) : Int) := by
      exact_mod_cast h2
    simp only [Nat.cast_add, Nat.cast_one] at this
    linarith

/-- **Routine.**

A sign times a number between -1 and 1 is at most 1. -/
private theorem signed_le_one (n : Nat) (g : Int) (hlo : -1 ≤ g) (hhi : g ≤ 1) :
    (-1 : Int) ^ n * g ≤ 1 := by
  -- The sign is +1 or −1.
  rcases neg_one_pow_eq_or Int n with h | h
  -- With +1 the product is g, at most 1.
  · rw [h]
    linarith
  -- With −1 the product is −g, at most 1 since g is at least −1.
  · rw [h]
    linarith

/-- **The spread bound**, as a step from Legendre's count. -/
theorem interval_spread_bound_step (hL : legendre_count) : interval_spread_bound := by
  -- Take the wheels, two starting points and the length.
  intro W x y L hW
  -- For each choice of wheels, the signed difference of the two stretches' multiples is at most 1:
  have key : ∀ S ∈ W.powerset,
      (-1 : Int) ^ S.card * ((((x + L) / S.prod id : Nat) : Int) - ((x / S.prod id : Nat) : Int)
        - ((((y + L) / S.prod id : Nat) : Int) - ((y / S.prod id : Nat) : Int))) ≤ 1 := by
    intro S _
    -- each stretch holds L/d or L/d + 1 multiples,
    obtain ⟨a1, a2⟩ := window_bounds x L (S.prod id)
    obtain ⟨b1, b2⟩ := window_bounds y L (S.prod id)
    -- so the difference is between −1 and 1.
    exact signed_le_one _ _ (by linarith) (by linarith)
  -- The difference of the survivor counts is the alternating sum of those differences (Legendre's
  -- count four times).
  have hsum : ((survivors_upto W (x + L)).card : Int) - (survivors_upto W x).card
      - (((survivors_upto W (y + L)).card : Int) - (survivors_upto W y).card)
      = ∑ S ∈ W.powerset, (-1 : Int) ^ S.card *
          ((((x + L) / S.prod id : Nat) : Int) - ((x / S.prod id : Nat) : Int)
            - ((((y + L) / S.prod id : Nat) : Int) - ((y / S.prod id : Nat) : Int))) := by
    rw [hL W (x + L) hW, hL W x hW, hL W (y + L) hW, hL W y hW]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    ring
  -- Each term is at most 1,
  have hle : ∑ S ∈ W.powerset, (-1 : Int) ^ S.card *
          ((((x + L) / S.prod id : Nat) : Int) - ((x / S.prod id : Nat) : Int)
            - ((((y + L) / S.prod id : Nat) : Int) - ((y / S.prod id : Nat) : Int)))
      ≤ ∑ S ∈ W.powerset, (1 : Int) := Finset.sum_le_sum key
  -- and there are 2^(number of wheels) terms.
  have hcard : ∑ S ∈ W.powerset, (1 : Int) = 2 ^ W.card := by
    rw [Finset.sum_const, Finset.card_powerset]
    simp
  -- So the difference is at most 2^(number of wheels).
  linarith

/-- **Routine.**

From 1 to `X`, the numbers in column `r` (1 or 5) number `X + 6 - r`
divided by 6, rounded down. -/
private theorem class_count (X r : Nat) (hr : r = 1 ∨ r = 5) :
    ((Finset.Icc 1 X).filter (fun m => m % 6 = r)).card = (X + 6 - r) / 6 := by
  -- Build up X one step at a time.
  induction X with
  -- At X = 0 there are none.
  | zero => rcases hr with rfl | rfl <;> simp
  | succ X ih =>
    -- Adding X + 1 adds one exactly when X + 1 lands in column r.
    rw [Finset.card_filter, Finset.sum_Icc_succ_top (by omega), ← Finset.card_filter, ih]
    split_ifs with h <;> omega

/-- **Routine.**

A prime wheel other than 2 and 3 leaves remainder 1 or 5 on division by 6. -/
private theorem prime_mod_six {q : Nat} (hqp : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    q % 6 = 1 ∨ q % 6 = 5 := by
  -- The wheel is not even,
  have n2 : ¬ 2 ∣ q := fun h => hq2 ((hqp.eq_one_or_self_of_dvd 2 h).resolve_left (by norm_num)).symm
  -- and not a multiple of 3,
  have n3 : ¬ 3 ∣ q := fun h => hq3 ((hqp.eq_one_or_self_of_dvd 3 h).resolve_left (by norm_num)).symm
  -- so it leaves 1 or 5.
  omega

/-- **Routine.**

A product of numbers each leaving remainder 1 or 5 on division by 6 does
too. -/
private theorem prod_mod_six (S : Finset Nat) (h : ∀ q ∈ S, q % 6 = 1 ∨ q % 6 = 5) :
    S.prod id % 6 = 1 ∨ S.prod id % 6 = 5 := by
  -- Check that remainders 1 and 5 are closed under multiplication, and that the empty product 1
  -- qualifies.
  refine Finset.prod_induction id (fun d => d % 6 = 1 ∨ d % 6 = 5) ?_ ?_ ?_
  · intro a b ha hb
    -- 1 × 1 = 1, 1 × 5 = 5, 5 × 5 = 25 → 1.
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> (rw [Nat.mul_mod, ha, hb]; decide)
  · decide
  · intro q hq
    exact h q hq

/-- **Step.**

For a multiplier `d` leaving remainder 1 or 5 on division by 6, the
multipliers from 1 to `X` putting `d`'s multiple in the 6n-1 column and in the
6n+1 column differ by at most one. -/
private theorem column_pair (d X : Nat) (hd : d % 6 = 1 ∨ d % 6 = 5) :
    ((((Finset.Icc 1 X).filter (fun m => (d * m) % 6 = 5)).card : Int)
        - ((Finset.Icc 1 X).filter (fun m => (d * m) % 6 = 1)).card ≤ 1) ∧
      (-1 ≤ (((Finset.Icc 1 X).filter (fun m => (d * m) % 6 = 5)).card : Int)
        - ((Finset.Icc 1 X).filter (fun m => (d * m) % 6 = 1)).card) := by
  have hm := fun m => Nat.mul_mod d m 6
  -- Two cases on d.
  rcases hd with hd | hd
  -- d leaves 1: d m is in column 5 exactly when m is, and in column 1 exactly when m is.
  · have e5 : (Finset.Icc 1 X).filter (fun m => (d * m) % 6 = 5)
        = (Finset.Icc 1 X).filter (fun m => m % 6 = 5) :=
      Finset.filter_congr (fun m _ => by have := hm m; rw [hd] at this; omega)
    have e1 : (Finset.Icc 1 X).filter (fun m => (d * m) % 6 = 1)
        = (Finset.Icc 1 X).filter (fun m => m % 6 = 1) :=
      Finset.filter_congr (fun m _ => by have := hm m; rw [hd] at this; omega)
    -- The column counts up to X are (X + 1)/6 and (X + 5)/6, which differ by at most 1.
    rw [e5, e1, class_count X 5 (Or.inr rfl), class_count X 1 (Or.inl rfl)]
    omega
  -- d leaves 5: d swaps the columns.
  · have e5 : (Finset.Icc 1 X).filter (fun m => (d * m) % 6 = 5)
        = (Finset.Icc 1 X).filter (fun m => m % 6 = 1) :=
      Finset.filter_congr (fun m _ => by have := hm m; rw [hd] at this; omega)
    have e1 : (Finset.Icc 1 X).filter (fun m => (d * m) % 6 = 1)
        = (Finset.Icc 1 X).filter (fun m => m % 6 = 5) :=
      Finset.filter_congr (fun m _ => by have := hm m; rw [hd] at this; omega)
    -- The same two counts, swapped.
    rw [e5, e1, class_count X 5 (Or.inr rfl), class_count X 1 (Or.inl rfl)]
    omega

/-- **The column-imbalance bound**, as a step from the column form of
Legendre's count. -/
theorem column_imbalance_bound_step (hC : column_legendre_count) : column_imbalance_bound := by
  -- Take the wheels (including 2 and 3) and a point x.
  intro W x hW h2 h3
  -- Every product of other wheels leaves remainder 1 or 5:
  have hdS : ∀ S ∈ ((W.erase 2).erase 3).powerset, S.prod id % 6 = 1 ∨ S.prod id % 6 = 5 := by
    intro S hS
    -- each other wheel is a prime other than 2 and 3,
    refine prod_mod_six S (fun q hq => ?_)
    have hq' := Finset.mem_powerset.mp hS hq
    have hq3 : q ≠ 3 := Finset.ne_of_mem_erase hq'
    have hqW := Finset.mem_of_mem_erase hq'
    -- so it leaves 1 or 5.
    exact prime_mod_six (hW q (Finset.mem_of_mem_erase hqW)) (Finset.ne_of_mem_erase hqW) hq3
  -- There are (number of wheels − 2) other wheels.
  have hcard : ((W.erase 2).erase 3).card = W.card - 2 := by
    have h3' : 3 ∈ W.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h3⟩
    rw [Finset.card_erase_of_mem h3', Finset.card_erase_of_mem h2]
    omega
  -- The column difference is the alternating sum, over choices of other wheels, of the column
  -- differences of their multipliers.
  have hdiff : ((column_survivors_upto W 5 x).card : Int) - (column_survivors_upto W 1 x).card
      = ∑ S ∈ ((W.erase 2).erase 3).powerset, (-1 : Int) ^ S.card *
          ((((Finset.Icc 1 (x / S.prod id)).filter (fun m => (S.prod id * m) % 6 = 5)).card : Int)
            - ((Finset.Icc 1 (x / S.prod id)).filter (fun m => (S.prod id * m) % 6 = 1)).card) := by
    rw [hC W 5 x hW h2 h3 (Or.inr rfl), hC W 1 x hW h2 h3 (Or.inl rfl)]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    ring
  -- Each signed term is at most 1 (lemma above) ...
  have hup : ∀ S ∈ ((W.erase 2).erase 3).powerset, (-1 : Int) ^ S.card *
      ((((Finset.Icc 1 (x / S.prod id)).filter (fun m => (S.prod id * m) % 6 = 5)).card : Int)
        - ((Finset.Icc 1 (x / S.prod id)).filter (fun m => (S.prod id * m) % 6 = 1)).card) ≤ 1 := by
    intro S hS
    obtain ⟨a1, a2⟩ := column_pair (S.prod id) (x / S.prod id) (hdS S hS)
    exact signed_le_one _ _ a2 a1
  -- ... and so is each term with the opposite sign.
  have hlo : ∀ S ∈ ((W.erase 2).erase 3).powerset, (-1 : Int) ^ S.card *
      (-((((Finset.Icc 1 (x / S.prod id)).filter (fun m => (S.prod id * m) % 6 = 5)).card : Int)
        - ((Finset.Icc 1 (x / S.prod id)).filter (fun m => (S.prod id * m) % 6 = 1)).card)) ≤ 1 := by
    intro S hS
    obtain ⟨a1, a2⟩ := column_pair (S.prod id) (x / S.prod id) (hdS S hS)
    exact signed_le_one _ _ (by linarith) (by linarith)
  -- There are 2^(number of wheels − 2) terms.
  have hsum1 : ∑ S ∈ ((W.erase 2).erase 3).powerset, (1 : Int) = 2 ^ (W.card - 2) := by
    rw [Finset.sum_const, Finset.card_powerset, hcard]
    simp
  -- Sum both bounds over all terms.
  have hU := Finset.sum_le_sum hup
  have hL := Finset.sum_le_sum hlo
  simp only [mul_neg, Finset.sum_neg_distrib] at hL
  -- Both directions follow.
  constructor <;> linarith

end RNS.SpreadBounds
