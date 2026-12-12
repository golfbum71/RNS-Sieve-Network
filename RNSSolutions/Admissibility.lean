/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Algebra.Field.ZMod        -- remainders modulo a prime form a field
import Mathlib.Tactic.Push               -- `push Not`
import Mathlib.Tactic.NormNum.Prime            -- `norm_num` proving small numbers prime
import RNSNetwork.Nodes.Admissibility.Conclusions

/-!
# Proofs for Admissibility

Proves the four conclusions of `RNS.Admissibility`. Each tactic proof is
copied from `rns_sieve_6.lean` (Part B Step 1 and Part D); the only changes
are an `unfold` of the stated claim at the start, and the helper
`admissible_of_large_primes` renamed `admissible_of_large_primes_aux` so it
does not collide with the claim of the same name.
-/

namespace RNS.Admissibility

/-- **Routine.** A pattern covers at most as many positions of a wheel as it has offsets: the
covered positions are the offsets' remainders, and there can be no more remainders than offsets. -/
private theorem w_le_card (T : Finset Nat) (p : Nat) : w T p ≤ T.card := by
  -- `w` is the number of distinct remainders of the offsets on this wheel, the image of the offsets
  -- under "remainder on division by the wheel".
  unfold w
  -- Taking an image never makes a finite set bigger.
  exact Finset.card_image_le

/-- **Key.** Only the small wheels matter: if every wheel no larger than the number of offsets keeps
a free position, then every wheel does. -/
private theorem admissible_of_large_primes_aux (T : Finset Nat) :
    (∀ p, p.Prime → p ≤ T.card → w T p < p) → is_admissible T := by
  -- Take any prime wheel. We must show the pattern leaves at least one of its positions free.
  intro h p hp
  -- Two cases: the wheel is small (no larger than the number of offsets) or large.
  by_cases hle : p ≤ T.card
  -- A small wheel keeps a free position by the hypothesis.
  · exact h p hp hle
  -- A large wheel has more positions than the pattern has offsets.
  · push Not at hle
    -- So the covered positions (at most the number of offsets) are fewer than the wheel's
    -- positions.
    exact lt_of_le_of_lt (w_le_card T p) hle

/-- The claim `admissible_of_large_primes`: it is exactly the helper above. -/
theorem admissible_of_large_primes_holds : admissible_of_large_primes := by
  unfold admissible_of_large_primes
  exact admissible_of_large_primes_aux

/-- The claim `zero_two_admissible`: the twin pattern {0, 2} keeps a free position on every wheel. -/
theorem zero_two_admissible_holds : zero_two_admissible := by
  unfold zero_two_admissible
  -- By the key step, only wheels no larger than 2 (the number of offsets) need checking.
  apply admissible_of_large_primes_aux
  intro p hp hle
  -- The pattern {0, 2} has two offsets.
  have hcard : ({0, 2} : Finset Nat).card = 2 := by decide
  rw [hcard] at hle
  -- The only prime no larger than 2 is 2 itself.
  have hp2 : p = 2 := by
    have := hp.two_le
    omega
  -- On the wheel of size 2 both offsets have remainder 0, so only one of its two positions is
  -- covered; Lean checks this by computation.
  subst hp2
  decide

/-- The claim `zero_two_four_not_admissible`: the pattern {0, 2, 4} covers every position of the
wheel of size 3. -/
theorem zero_two_four_not_admissible_holds : zero_two_four_not_admissible := by
  unfold zero_two_four_not_admissible
  -- Suppose, for contradiction, that the pattern were admissible.
  intro h
  -- Then the wheel of size 3 would keep a free position.
  have h3 := h 3 (by norm_num)
  -- But 0, 2 and 4 leave remainders 0, 2 and 1 on division by 3: all three positions are covered.
  -- Lean checks this by computation, giving the contradiction.
  exact absurd h3 (by decide)

/-- **Routine.** The evenly spaced run 0, spacing, 2 × spacing, ... with `k` terms has exactly `k`
different offsets, as long as the spacing is not zero. -/
private theorem ap_offsets_card (d k : Nat) (hd : d ≠ 0) : (ap_offsets d k).card = k := by
  -- The run is the image of 0, 1, ..., k − 1 under "multiply by the spacing".
  unfold ap_offsets
  -- Multiplying by a nonzero spacing never sends two different numbers to the same place.
  have hinj : Function.Injective (fun i : Nat => i * d) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) hab
  -- So the image has as many elements as 0, 1, ..., k − 1, which is `k`.
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- **Step.** When the wheel divides the spacing, every term of the run has remainder 0, so the run
covers exactly one position of that wheel. -/
private theorem w_ap_offsets_of_dvd (d k p : Nat) (_hp : p.Prime) (hdvd : p ∣ d)
    (hk : 1 ≤ k) : w (ap_offsets d k) p = 1 := by
  unfold w ap_offsets
  rw [Finset.image_image]
  -- Restate the goal: the set of remainders of the terms has exactly one element.
  show ((Finset.range k).image (fun i => i * d % p)).card = 1
  -- Show that set is exactly {0}.
  have himg : (Finset.range k).image (fun i => i * d % p) = {0} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    constructor
    -- Every term is a multiple of the spacing, hence of the wheel, so its remainder is 0.
    · rintro ⟨i, _, rfl⟩
      obtain ⟨c, hc⟩ := hdvd.mul_left i
      rw [hc]
      exact Nat.mul_mod_right p c
    -- Conversely, 0 is the remainder of the first term (the term 0 itself).
    · rintro rfl
      exact ⟨0, by omega, by simp⟩
  -- A one-element set has size one.
  rw [himg]
  exact Finset.card_singleton 0

/-- **Step.** When the wheel does not divide the spacing and the run is at least as long as the
wheel, the run covers every position of that wheel. -/
private theorem w_ap_offsets_of_not_dvd (d k p : Nat) (hp : p.Prime) (hnd : ¬ p ∣ d)
    (hpk : p ≤ k) : w (ap_offsets d k) p = p := by
  -- The remainders on a prime wheel form a field, so the spacing can be divided by.
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.pos.ne'⟩
  unfold w ap_offsets
  rw [Finset.image_image]
  -- Restate the goal: the set of remainders of the terms has as many elements as the wheel.
  show ((Finset.range k).image (fun i => i * d % p)).card = p
  -- Show that set is all of 0, 1, ..., wheel − 1.
  have himg : (Finset.range k).image (fun i => i * d % p) = Finset.range p := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    -- Every remainder is below the wheel.
    · rintro ⟨i, _, rfl⟩
      exact Nat.mod_lt _ hp.pos
    -- Conversely, take any position `x` of the wheel; we find a term of the run landing on it.
    · intro hxp
      -- The spacing is not 0 on this wheel, because the wheel does not divide it.
      have hdne : (d : ZMod p) ≠ 0 := fun h => hnd ((ZMod.natCast_eq_zero_iff d p).mp h)
      -- Let `y` be the position divided by the spacing, worked out on the wheel. This is the term
      -- number we want.
      set y : ZMod p := (x : ZMod p) * (d : ZMod p)⁻¹ with hydef
      -- That term number is below the wheel, hence below the run's length.
      have hylt : y.val < p := ZMod.val_lt y
      have hyk : y.val < k := lt_of_lt_of_le hylt hpk
      refine ⟨y.val, hyk, ?_⟩
      -- Term number `y` times the spacing equals the position `x` on the wheel, because `y` was `x`
      -- divided by the spacing.
      have hcast : ((y.val * d : ℕ) : ZMod p) = (x : ZMod p) := by
        push_cast
        rw [ZMod.natCast_rightInverse y, hydef, mul_assoc, inv_mul_cancel₀ hdne, mul_one]
      -- Now turn that equality on the wheel back into an equality of ordinary remainders.
      have hlt : (y.val * d) % p < p := Nat.mod_lt _ hp.pos
      have heqcast : (((y.val * d) % p : ℕ) : ZMod p) = ((x : ℕ) : ZMod p) := by
        rw [ZMod.natCast_mod (y.val * d) p]
        exact hcast
      have hveq := congrArg ZMod.val heqcast
      rwa [ZMod.val_cast_of_lt hlt, ZMod.val_cast_of_lt hxp] at hveq
  -- So the covered positions are all the wheel's positions.
  rw [himg, Finset.card_range]

/-- The claim `ap_offsets_admissible_iff` (Lagrange-Waring): an evenly spaced run is admissible
exactly when every prime up to its length divides the spacing. -/
theorem ap_offsets_admissible_iff_holds : ap_offsets_admissible_iff := by
  unfold ap_offsets_admissible_iff
  intro d k hd
  -- Two directions.
  constructor
  -- First direction: admissible means every small prime divides the spacing.
  · intro hadm p hp hpk
    unfold is_admissible at hadm
    -- If some small prime did not divide the spacing, the run would cover every position of that
    -- wheel (step above), contradicting admissibility.
    by_contra hnd
    have hw := w_ap_offsets_of_not_dvd d k p hp hnd hpk
    have hlt := hadm p hp
    omega
  -- Second direction: if every small prime divides the spacing, the run is admissible.
  · intro hall
    -- By the key step, only wheels no larger than the run's length need checking.
    apply admissible_of_large_primes_aux
    intro p hp hple
    -- The run's number of offsets is its length.
    rw [ap_offsets_card d k hd] at hple
    have h2 := hp.two_le
    -- The run has at least one term, since the wheel (at least 2) is no larger than its length.
    have hk1 : 1 ≤ k := by omega
    -- This wheel divides the spacing, so the run covers only one of its positions, fewer than the
    -- wheel's size.
    have hdvd := hall p hp hple
    rw [w_ap_offsets_of_dvd d k p hp hdvd hk1]
    exact hp.one_lt

end RNS.Admissibility

#print axioms RNS.Admissibility.admissible_of_large_primes_holds
#print axioms RNS.Admissibility.zero_two_admissible_holds
#print axioms RNS.Admissibility.zero_two_four_not_admissible_holds
#print axioms RNS.Admissibility.ap_offsets_admissible_iff_holds
