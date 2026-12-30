/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.NumberTheory.PrimeCounting   -- `Nat.primesLE`
import Mathlib.Data.Nat.ModEq              -- `Nat.ModEq.cancel_right_of_coprime`
import Mathlib.Tactic.Ring
import RNSNetwork.Vocabulary
import RNSNetwork.Nodes.Wheel6.Conclusions

/-!
# Routine facts about the wheels, shared by several proofs

Small facts read straight off the shared definitions, kept once.

* `card_primes_Ioc_add_primeCounting`: the primes in a window plus the primes below it are the
  primes up to its top.
* `mod_six_cases`: given the claim `Wheel6.prime_gt_three_is_candidate`, a prime above 3
  leaves remainder 1 or 5 on division by 6.
* `mem_active_primes`: the active wheels are the primes below the limit.
* `prime_of_mem_active_primes`: every active wheel is a prime.
* `primorial_modulus_pos`: the combined cycle is positive.
* `primorial_modulus_eq`, `dvd_primorial_modulus`: the combined cycle is the product of the
  wheels, so every wheel divides it.
* `primesLE_eq_active_primes`: Mathlib's "primes up to n" are the wheels below n + 1.
* `w_le`: a pattern covers at most every position of a wheel.
* `w_eq_card_of_lt`, `w_singleton_zero`: positions covered by a pattern whose
  offsets are all below the wheel, and by the single offset 0.
* `singular_series_delta`, `singular_series_factor_eq_one_add`: a wheel's singular-series
  factor, written as 1 plus a small difference.
* `card_ap_offsets_le`: an evenly spaced run has at most as many offsets as terms.
* `w_ap_offsets_of_dvd`: a wheel dividing the spacing of an evenly spaced run
  is covered at one position only.
* `w_ap_offsets_of_not_dvd`: any other prime wheel is covered at as many
  positions as the run has terms, until the whole wheel is covered.
-/

namespace RNS.WheelFacts

/-- **Routine.** The primes above `lo` up to `hi`, together with the primes up to `lo`, are the primes
up to `hi`. -/
theorem card_primes_Ioc_add_primeCounting {lo hi : ℕ} (h : lo ≤ hi) :
    ((Finset.Ioc lo hi).filter Nat.Prime).card + Nat.primeCounting lo = Nat.primeCounting hi := by
  have hsub : Nat.primesLE lo ⊆ Nat.primesLE hi := Nat.primesLE_mono h
  -- The primes up to hi that are not up to lo are the primes in the window.
  have heq : Nat.primesLE hi \ Nat.primesLE lo = (Finset.Ioc lo hi).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by by_contra hc; exact h3 ⟨by omega, h2⟩, h1⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h3⟩, fun h' => absurd h'.1 (by omega)⟩
  have h' := Finset.card_sdiff_add_card_eq_card hsub
  rwa [heq, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h'

/-- **Routine.** Given the claim `Wheel6.prime_gt_three_is_candidate`, a prime above 3 leaves
remainder 1 or 5 on division by 6. -/
theorem mod_six_cases (h_w6 : RNS.Wheel6.prime_gt_three_is_candidate) {p : Nat} (hp : p.Prime)
    (h3 : 3 < p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h := h_w6 p hp h3
  unfold is_candidate at h
  simpa only [Bool.or_eq_true, beq_iff_eq] using h

/-- **Routine.** The active wheels are the primes below the limit. -/
theorem mem_active_primes {limit q : Nat} : q ∈ active_primes limit ↔ q < limit ∧ q.Prime := by
  unfold active_primes
  rw [Finset.mem_filter, Finset.mem_range]

/-- **Routine.** Everything in the list of active wheels is a prime. -/
theorem prime_of_mem_active_primes {limit q : Nat} (hq : q ∈ active_primes limit) :
    q.Prime :=
  (mem_active_primes.mp hq).2

/-- **Routine.** The combined cycle (the product of the wheels) is positive. -/
theorem primorial_modulus_pos (limit : Nat) : 0 < primorial_modulus limit := by
  unfold primorial_modulus
  -- A product of positive numbers is positive; each wheel is a prime, hence positive.
  exact Finset.prod_pos fun q hq => (prime_of_mem_active_primes hq).pos

/-- **Routine.** The combined cycle is the product of the active wheels (its definition). -/
theorem primorial_modulus_eq (limit : Nat) :
    primorial_modulus limit = (active_primes limit).prod id := rfl

/-- **Routine.** Every active wheel divides the combined cycle. -/
theorem dvd_primorial_modulus {limit q : Nat} (hq : q ∈ active_primes limit) :
    q ∣ primorial_modulus limit := by
  rw [primorial_modulus_eq]
  exact Finset.dvd_prod_of_mem id hq

/-- **Routine.** Mathlib's "primes up to `n`" is the network's wheel set below `n + 1`. -/
theorem primesLE_eq_active_primes (n : ℕ) : Nat.primesLE n = active_primes (n + 1) := by
  -- Mathlib's stated unfolding, then only the network's `active_primes` is unfolded.
  rw [Nat.primesLE_eq_filter_range]
  rfl

/-- **Routine.** A pattern covers at most `q` positions on the wheel of size `q`. -/
theorem w_le (T : Finset Nat) {q : Nat} (hq : 0 < q) : w T q ≤ q := by
  unfold w
  -- The covered positions are remainders, so they lie in 0, 1, ..., q − 1.
  calc (T.image (fun t => t % q)).card ≤ (Finset.range q).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Nat.mod_lt t hq)
    _ = q := Finset.card_range q

/-- **Routine.** If every offset is below the wheel, the pattern covers exactly as many positions as
it has offsets. -/
theorem w_eq_card_of_lt (T : Finset Nat) (p : Nat) (hT : ∀ t ∈ T, t < p) :
    w T p = T.card := by
  unfold w
  -- Each offset is its own remainder,
  have himg : T.image (fun t => t % p) = T := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨t, htT, rfl⟩
      rwa [Nat.mod_eq_of_lt (hT t htT)]
    · intro hx
      exact ⟨x, hx, Nat.mod_eq_of_lt (hT x hx)⟩
  -- so the covered positions are the offsets themselves.
  rw [himg]

/-- **Routine.** The single offset 0 covers one position on every wheel. -/
theorem w_singleton_zero (q : Nat) : w ({0} : Finset Nat) q = 1 := by
  simp [w]

/-- A wheel's singular-series factor minus 1: how far it is from a wheel that blocks nothing
extra. -/
noncomputable def singular_series_delta (T : Finset Nat) (p : Nat) : Real :=
  singular_series_factor T p - 1

/-- **Routine.** The factor is 1 plus that difference. -/
theorem singular_series_factor_eq_one_add (T : Finset Nat) (p : Nat) :
    singular_series_factor T p = 1 + singular_series_delta T p := by
  unfold singular_series_delta
  ring

/-- **Routine.** An evenly spaced run has at most as many different offsets as terms. -/
theorem card_ap_offsets_le (d k : Nat) : (ap_offsets d k).card ≤ k := by
  -- The offsets are the image of the term numbers 0, 1, ..., k − 1.
  unfold ap_offsets
  exact Finset.card_image_le.trans (Finset.card_range k).le

/-- **Step.** When the wheel divides the spacing, every term of the run has remainder 0, so the run
covers exactly one position of that wheel. -/
theorem w_ap_offsets_of_dvd {d k p : Nat} (hdvd : p ∣ d) (hk : 1 ≤ k) :
    w (ap_offsets d k) p = 1 := by
  unfold w ap_offsets
  -- The covered positions are the remainders of the terms.
  simp only [Finset.image_image, Function.comp_def]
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

/-- **Key.** When a prime wheel does not divide the spacing, the terms of the run land on different
positions until the wheel is full. So the run covers as many positions as it has terms, or the
whole wheel, whichever is smaller. -/
theorem w_ap_offsets_of_not_dvd {d k p : Nat} (hp : p.Prime) (hnd : ¬ p ∣ d) :
    w (ap_offsets d k) p = min k p := by
  unfold w ap_offsets
  -- The covered positions are the remainders of the terms.
  simp only [Finset.image_image, Function.comp_def]
  -- Among the first `min k p` terms, different term numbers give different remainders:
  have hinj : Set.InjOn (fun i => i * d % p) ↑(Finset.range (min k p)) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range, lt_min_iff] at hi hj
    -- the spacing shares no factor with the wheel, so it can be cancelled,
    have hmod : i % p = j % p :=
      Nat.ModEq.cancel_right_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd) hij
    -- and both term numbers are below the wheel, so they are their own remainders.
    rwa [Nat.mod_eq_of_lt hi.2, Nat.mod_eq_of_lt hj.2] at hmod
  apply le_antisymm
  -- At most: there are `k` terms, and only `p` remainders.
  · apply le_min
    · exact Finset.card_image_le.trans (Finset.card_range k).le
    · have hsub : (Finset.range k).image (fun i => i * d % p) ⊆ Finset.range p := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)
      exact (Finset.card_le_card hsub).trans (Finset.card_range p).le
  -- At least: the first `min k p` terms already give that many.
  · calc min k p = ((Finset.range (min k p)).image (fun i => i * d % p)).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ ((Finset.range k).image (fun i => i * d % p)).card :=
          Finset.card_le_card
            (Finset.image_subset_image (Finset.range_subset_range.mpr (min_le_left k p)))

/-- **Key.** A composite number below `L³` whose prime factors are all at least `L` is its smallest
prime factor times one more prime, both at least `L`, the smaller first. (If the cofactor were
composite it would be at least `L²`, and the number at least `L³`.) Shared by `AlmostPrimeWindow`,
`FortunateCeiling` and `ChenWeights`. -/
theorem split_below_cube {L n : Nat} (hn : 1 < n) (hnp : ¬ n.Prime) (hcube : n < L * L * L)
    (hge : ∀ q, q.Prime → q ∣ n → L ≤ q) :
    ∃ p r : Nat, p.Prime ∧ r.Prime ∧ L ≤ p ∧ p ≤ r ∧ n = p * r := by
  -- Let p be the smallest prime factor of n; it is at least L, and at most every prime factor.
  have hpP : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpL : L ≤ n.minFac := hge _ hpP (Nat.minFac_dvd n)
  have hple : ∀ q, q.Prime → q ∣ n → n.minFac ≤ q :=
    fun q hq hqn => Nat.minFac_le_of_dvd hq.two_le hqn
  -- Write n = p × r.
  obtain ⟨r, hr⟩ := Nat.minFac_dvd n
  generalize n.minFac = p at hr hpP hpL hple
  -- r is not 1 (n is not prime) and not 0 (n is above 1).
  have hr1 : r ≠ 1 := by
    rintro rfl
    exact hnp (by rw [hr, mul_one]; exact hpP)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    omega
  -- r divides n.
  have hrn : r ∣ n := ⟨p, by rw [hr, Nat.mul_comm]⟩
  -- r is prime:
  have hrp : r.Prime := by
    -- otherwise its smallest prime factor divides n, so is at least L,
    by_contra hrp
    have hdm : r.minFac ∣ n := (Nat.minFac_dvd r).trans hrn
    have hL2 : L ≤ r.minFac := hge _ (Nat.minFac_prime hr1) hdm
    -- its square is at most r, so r is at least L²,
    have hsq : r.minFac ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hrp
    rw [pow_two] at hsq
    have hLLr : L * L ≤ r := le_trans (Nat.mul_le_mul hL2 hL2) hsq
    -- and then n = p × r is at least L³. Contradiction.
    have hbig : L * L * L ≤ n := by
      rw [hr, Nat.mul_comm (L * L) L]
      exact Nat.mul_le_mul hpL hLLr
    omega
  exact ⟨p, r, hpP, hrp, hpL, hple r hrp hrn, hr⟩

end RNS.WheelFacts
