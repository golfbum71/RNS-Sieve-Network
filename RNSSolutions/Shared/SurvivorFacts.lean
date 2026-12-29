/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Data.Finset.Card

/-!
# Routine facts about survivors, shared by several proofs

* `survives_add_mul_prod`: adding a whole number of cycles does not change whether a number
  survives.
* `filter_one_wheel_removed`: Meissel's identity for any test that multiplying by the new prime
  carries to another test. With no test it is Legendre's recurrence; with the column test it is
  the column form.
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

/-- **Key** (Meissel's identity, with a test). Let the test `C'` be what the test `C` says after
multiplying by the new prime `p`. Then the survivors of `W` and `p` up to `N` passing `C`, plus
the survivors of `W` up to `N / p` passing `C'`, are the survivors of `W` up to `N` passing `C`:
the survivors that `p` divides are exactly `p` times the survivors up to `N / p`. -/
theorem filter_one_wheel_removed (W : Finset Nat) (p N : Nat) (C C' : Nat → Prop)
    [DecidablePred C] [DecidablePred C'] (hp : p.Prime) (hW : ∀ q ∈ W, q.Prime) (hpW : p ∉ W)
    (hC : ∀ j, C (p * j) ↔ C' j) :
    ((survivors_upto (insert p W) N).filter C).card + ((survivors_upto W (N / p)).filter C').card
      = ((survivors_upto W N).filter C).card := by
  -- The new survivors passing C are the old ones passing C that p does not divide.
  have hins : (survivors_upto (insert p W) N).filter C
      = ((survivors_upto W N).filter C).filter (fun k => ¬ p ∣ k) := by
    ext k
    simp only [survivors_upto, Finset.mem_filter, Finset.forall_mem_insert]
    tauto
  -- Those p divides are p times the old survivors up to N / p passing C′:
  have himg : ((survivors_upto W N).filter C).filter (fun k => p ∣ k)
      = ((survivors_upto W (N / p)).filter C').image (fun j => p * j) := by
    ext k
    simp only [survivors_upto, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    -- a multiple k = p × (k / p) gives k / p,
    · rintro ⟨⟨⟨⟨hk1, hkN⟩, hsurv⟩, hkC⟩, hpk⟩
      have hcancel : p * (k / p) = k := Nat.mul_div_cancel' hpk
      refine ⟨k / p, ⟨⟨⟨?_, Nat.div_le_div_right hkN⟩, ?_⟩, ?_⟩, hcancel⟩
      -- which is at least 1,
      · rcases Nat.eq_zero_or_pos (k / p) with h0 | h0
        · rw [h0, Nat.mul_zero] at hcancel
          omega
        · omega
      -- survives W (a wheel dividing k / p would divide k),
      · intro q hq hqj
        have hqk : q ∣ p * (k / p) := Nat.dvd_mul_left_of_dvd hqj p
        rw [hcancel] at hqk
        exact hsurv q hq hqk
      -- and passes C′ (since p × (k / p) = k passes C).
      · apply (hC (k / p)).mp
        rw [hcancel]
        exact hkC
    -- Conversely p j for a survivor j up to N / p passing C′:
    · rintro ⟨j, ⟨⟨⟨hj1, hjN⟩, hsurv⟩, hjC⟩, rfl⟩
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, (hC j).mpr hjC⟩, Nat.dvd_mul_right p j⟩
      -- it is at least 1,
      · have hpos : 0 < p * j := Nat.mul_pos hp.pos (by omega)
        omega
      -- at most N,
      · calc p * j ≤ p * (N / p) := Nat.mul_le_mul (Nat.le_refl p) hjN
          _ ≤ N := Nat.mul_div_le N p
      -- and survives W: a wheel dividing p j divides p or j; it is not p (p is not in W), and it
      -- does not divide j.
      · intro q hq hqd
        rcases (hW q hq).dvd_mul.mp hqd with h | h
        · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq (hW q hq) hp).mp h
          exact hpW (by rw [← hqp]; exact hq)
        · exact hsurv q hq h
  -- Split the old survivors passing C into p's multiples and the rest,
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (survivors_upto W N).filter C) (fun k => p ∣ k)
  -- and multiplying by p does not merge numbers.
  have hinj : Function.Injective (fun j : Nat => p * j) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hp.pos hab
  rw [himg, Finset.card_image_of_injective _ hinj] at hsplit
  rw [hins]
  omega

end RNS.SurvivorFacts
