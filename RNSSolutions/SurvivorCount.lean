/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.Fintype.BigOperators -- `Fintype.card_piFinset`
import Mathlib.Tactic.NormNum.Prime            -- `norm_num` proving small numbers prime
import RNSNetwork.Nodes.CRT.Conclusions
import RNSNetwork.Nodes.SurvivorCount.Conclusions
import RNSSolutions.Shared.WheelFacts

/-!
# Proofs for SurvivorCount

Two of the three conclusions are proved as steps from the `CRT` claim, taken as
the hypothesis `h_crt`.

Idea: on one wheel, a pattern blocks the negatives of its offsets, so it leaves
free the wheel size minus the positions it covers. By the Chinese Remainder
Theorem a survivor of the combined cycle is a choice of one survivor on each
wheel, so the counts multiply. The twin pattern is the case {0, 2}.

The general-pattern counts are adapted from `rns_sieve_6.lean`, Part B Step 4.
-/

namespace RNS.SurvivorCount

open RNS.WheelFacts

/-! ## A general pattern -/

/-- **Step.** The negatives of the offsets take up as many positions of a wheel as the pattern
covers. -/
private theorem card_image_neg_cast (T : Finset Nat) (p : Nat) :
    (T.image (fun t : ℕ => -(t : ZMod p))).card = w T p := by
  -- An offset and its remainder sit at the same position, so only the remainders matter.
  have hrem : T.image (fun t : ℕ => -(t : ZMod p))
      = (T.image (fun t => t % p)).image (fun r : ℕ => -(r : ZMod p)) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro t _
    simp only [Function.comp_apply, ZMod.natCast_mod]
  -- Different remainders give different positions, and negation does not merge positions.
  have hinj : Set.InjOn (fun r : ℕ => -(r : ZMod p)) ↑(T.image (fun t => t % p)) := by
    intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨s, _, rfl⟩ := ha
    obtain ⟨t, _, rfl⟩ := hb
    simpa only [neg_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_mod] using hab
  -- So the count is the number of remainders, which is what `w` counts.
  rw [hrem, Finset.card_image_of_injOn hinj, w]

/-- **Step.** On one wheel, the positions blocked by a pattern are the negatives of the offsets, and
there are exactly as many of them as the pattern covers. -/
private theorem local_survivors_gen_card (T : Finset Nat) (p : Nat) (hp : p.Prime) :
    (local_survivors_gen T p hp).card = p - w T p := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  -- The blocked positions are those n where n + t = 0 for some offset t, that is, n = −t.
  have hforbid_eq : Finset.univ.filter (fun n : ZMod p => ∃ t ∈ T, n + (t : ZMod p) = 0)
      = T.image (fun t : ℕ => -(t : ZMod p)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨t, htT, heq⟩
      exact ⟨t, htT, (add_eq_zero_iff_eq_neg.mp heq).symm⟩
    · rintro ⟨t, htT, heq⟩
      exact ⟨t, htT, add_eq_zero_iff_eq_neg.mpr heq.symm⟩
  -- The survivors are everything except the blocked positions.
  have hcompl : local_survivors_gen T p hp
      = Finset.univ \ Finset.univ.filter (fun n : ZMod p => ∃ t ∈ T, n + (t : ZMod p) = 0) := by
    unfold local_survivors_gen
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_exists,
      not_and]
  -- So the survivors number wheel − (covered positions).
  rw [hcompl, hforbid_eq, Finset.card_sdiff, Finset.inter_univ, card_image_neg_cast,
    Finset.card_univ, ZMod.card]

/-- Survivors on one wheel: rests on no other node. -/
theorem local_survivor_count_holds : local_survivor_count := by
  -- This is exactly the lemma above.
  unfold local_survivor_count
  exact local_survivors_gen_card

/-- **Key.** Survivors of the whole cycle match one-for-one with choices of a surviving position on
each wheel, so their number is the product of the per-wheel counts. -/
private theorem wheel_survivors_gen_card_eq_prod (h_crt : RNS.CRT.crt_map_bijective)
    (T : Finset Nat) (limit : Nat) :
    (wheel_survivors_gen T limit).card =
      ∏ q : active_primes limit,
        (local_survivors_gen T q.1 (prime_of_mem_active_primes q.2)).card := by
  -- By the Chinese Remainder Theorem `crt_map` is one-for-one, and it takes the cycle's survivors
  -- exactly to the choices of one survivor per wheel.
  have hcard : (wheel_survivors_gen T limit).card
      = (Fintype.piFinset (fun q : active_primes limit =>
          local_survivors_gen T q.1 (prime_of_mem_active_primes q.2))).card := by
    apply Finset.card_bijective (crt_map limit) (h_crt limit)
    intro n
    unfold wheel_survivors_gen local_survivors_gen
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  -- The number of choices is the product of the per-wheel counts.
  rw [hcard, Fintype.card_piFinset]

/-- **Step:** the `CRT` claim implies the whole-cycle survivor count. -/
theorem general_survivor_count_step (h_crt : RNS.CRT.crt_map_bijective) :
    general_survivor_count := by
  unfold general_survivor_count
  -- Fix the pattern and the limit.
  intro T limit
  -- Write the count as a product over the wheels (lemma above).
  rw [wheel_survivors_gen_card_eq_prod h_crt, ← Finset.prod_coe_sort (active_primes limit)
      (fun q => q - w T q)]
  -- Compare the two products wheel by wheel.
  apply Finset.prod_congr rfl
  intro q _
  -- Each wheel contributes wheel − (covered positions).
  exact local_survivors_gen_card T q.1 (prime_of_mem_active_primes q.2)

/-! ## The twin pattern, a special case -/

/-- **Step.** The twin survivors are the survivors of the pattern {0, 2}: `n` avoids 0 and −2
exactly when `n` and `n + 2` both avoid 0. -/
private theorem wheel_survivors_eq_gen_zero_two (limit : Nat) :
    wheel_survivors limit = wheel_survivors_gen {0, 2} limit := by
  ext n
  unfold wheel_survivors wheel_survivors_gen
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, Nat.cast_zero, Nat.cast_ofNat, add_zero,
    ne_eq, add_eq_zero_iff_eq_neg]

/-- **Step.** The pattern {0, 2} covers one position of the wheel of size 2, and two positions of
every other wheel. -/
private theorem w_zero_two {q : Nat} (hq : q.Prime) :
    w {0, 2} q = if q = 2 then 1 else 2 := by
  by_cases h : q = 2
  -- On the wheel of size 2 both offsets have remainder 0; Lean checks it directly.
  · subst h
    decide
  -- On a larger wheel the offsets are their own remainders, and they differ.
  · have hlt : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm h)
    rw [if_neg h]
    unfold w
    simp only [Finset.image_insert, Finset.image_singleton, Nat.zero_mod, Nat.mod_eq_of_lt hlt]
    exact Finset.card_pair (by norm_num)

/-- **Step:** the `CRT` claim implies the twin-pattern survivor count, as the case {0, 2} of the
whole-cycle count. -/
theorem twin_survivor_count_step (h_crt : RNS.CRT.crt_map_bijective) :
    twin_survivor_count := by
  -- Fix the limit.
  unfold twin_survivor_count
  intro limit
  -- The twin survivors are the survivors of {0, 2}, counted by the general formula.
  rw [wheel_survivors_eq_gen_zero_two, general_survivor_count_step h_crt {0, 2} limit]
  -- Compare the two products wheel by wheel.
  apply Finset.prod_congr rfl
  intro q hq
  rw [w_zero_two (prime_of_mem_active_primes hq)]
  -- The wheel of size 2 contributes 1, every other wheel contributes wheel − 2.
  by_cases h : q = 2
  · simp [h]
  · simp [h]

end RNS.SurvivorCount

#print axioms RNS.SurvivorCount.twin_survivor_count_step
#print axioms RNS.SurvivorCount.local_survivor_count_holds
#print axioms RNS.SurvivorCount.general_survivor_count_step
