/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib
import RNSNetwork.Nodes.PigeonholeWheel.Conclusions

/-!
# Proofs for PigeonholeWheel

Rests on no other node. The one-pigeon lemmas (`lift_slot_injective`,
`lift_slot_bijective`, the closed copy and the open count) were checked on
Comparator Live (Lean v4.36.0-rc2, latest Mathlib) on 2026-11-09 before
being placed here.

The pigeonhole step is `Fintype.bijective_iff_injective_and_card`: the copies
of a position land on pairwise different slots, and there are as many copies
as slots, so every slot receives exactly one.
-/

namespace RNS.PigeonholeWheel

/-! ## One pigeon per wheel -/

/-- No two copies share a slot, because `q` does not divide `M`. -/
theorem lift_slot_injective (q M start : Nat) (hq : q.Prime) (hM : ¬ q ∣ M) :
    Function.Injective (lift_slot q M start) := by
  -- Positions on the new wheel form a field.
  have : Fact q.Prime := ⟨hq⟩
  -- Suppose copies i and j land on the same slot.
  intro i j hij
  unfold lift_slot at hij
  -- M is not 0 on the new wheel.
  have hMne : (M : ZMod q) ≠ 0 := fun h => hM ((ZMod.natCast_eq_zero_iff M q).mp h)
  push_cast at hij
  -- Cancel the starting position: i × M = j × M on the wheel,
  have hmul : (i.val : ZMod q) * (M : ZMod q) = (j.val : ZMod q) * (M : ZMod q) :=
    add_left_cancel hij
  -- cancel M: i = j on the wheel,
  have hicast : (i.val : ZMod q) = (j.val : ZMod q) := mul_right_cancel₀ hMne hmul
  -- and both are below q, so they are equal.
  have hival : (i.val : ZMod q).val = i.val := ZMod.val_cast_of_lt i.isLt
  have hjval : (j.val : ZMod q).val = j.val := ZMod.val_cast_of_lt j.isLt
  rw [hicast, hjval] at hival
  exact Fin.ext hival.symm

/-- **Pigeonhole.** `q` copies into `q` slots with no two sharing a slot:
every slot receives exactly one copy. -/
theorem lift_slot_bijective (q M start : Nat) (hq : q.Prime) (hM : ¬ q ∣ M) :
    Function.Bijective (lift_slot q M start) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  -- q copies into q slots, with no two sharing a slot,
  rw [Fintype.bijective_iff_injective_and_card]
  -- so the map is onto as well (same size on both sides).
  refine ⟨lift_slot_injective q M start hq hM, ?_⟩
  rw [Fintype.card_fin, ZMod.card]

/-- The claim `one_closed_copy`: the blocked slot 0 gets exactly one copy (pigeonhole). -/
theorem one_closed_copy_holds : one_closed_copy := by
  intro q M start hq hM
  exact (lift_slot_bijective q M start hq hM).existsUnique 0

/-- The claim `open_copies`. -/
theorem open_copies_holds : open_copies := by
  intro q M start hq hM
  have : NeZero q := ⟨hq.ne_zero⟩
  -- Every slot gets exactly one copy.
  have hbij := lift_slot_bijective q M start hq hM
  -- The open copies land exactly on the slots other than 0.
  have himg : (Finset.univ.filter (fun i : Fin q => lift_slot q M start i ≠ 0)).image
      (lift_slot q M start) = Finset.univ.erase (0 : ZMod q) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    -- An open copy lands on a nonzero slot,
    · rintro ⟨i, hi, rfl⟩
      exact hi
    -- and every nonzero slot comes from a copy, which is then open.
    · intro hx
      obtain ⟨i, hi⟩ := hbij.2 x
      exact ⟨i, by rw [hi]; exact hx, hi⟩
  -- So the open copies number q − 1, the nonzero slots.
  rw [← Finset.card_image_of_injective _ hbij.1, himg,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- **Routine.**

A copy sits on the blocked slot exactly when the wheel divides it. -/
theorem lift_slot_eq_zero_iff (q M start : Nat) (i : Fin q) :
    lift_slot q M start i = 0 ↔ q ∣ start + i.val * M := by
  -- The slot is 0 exactly when q divides the copy.
  unfold lift_slot
  exact ZMod.natCast_eq_zero_iff _ q

/-! ## Survivors carried wheel by wheel -/

/-- **Routine.**

A wheel that divides the cycle length closes a copy only if it closes the
original position. -/
private theorem dvd_of_dvd_lift {d x M i : Nat} (hdM : d ∣ M) (h : d ∣ x + i * M) :
    d ∣ x := by
  -- Rewrite as i × M + x.
  have h' : d ∣ i * M + x := by rwa [Nat.add_comm] at h
  -- d divides i × M, so it divides x.
  exact (Nat.dvd_add_right (hdM.mul_left i)).mp h'

/-- **Step.**

**One wheel step.** An open position `x` of the cycle of length `M` has a
copy, on slot 1 of the new wheel `a`, that is open on every wheel; the
pigeonhole step picks it. -/
private theorem lift_survivor (W : Finset Nat) (a M x : Nat) (ha : a.Prime)
    (haM : ¬ a ∣ M) (h6 : 6 ∣ M) (hWM : ∀ q ∈ W, q ∣ M) (hx : x < M)
    (hsx : survives W x) :
    ∃ i : Fin a, x + i.val * M < a * M ∧ (x + i.val * M) % M = x ∧
      survives (insert a W) (x + i.val * M) := by
  -- Positions on a form a field.
  have : Fact a.Prime := ⟨ha⟩
  -- Take the copy that lands on slot 1 of the new wheel (pigeonhole).
  obtain ⟨i, hi⟩ := (lift_slot_bijective a M x ha haM).2 1
  -- Three things to show.
  refine ⟨i, ?_, ?_, ?_⟩
  -- The copy is below a × M.
  · have hi1 : i.val + 1 ≤ a := i.isLt
    have h1 : (i.val + 1) * M ≤ a * M := Nat.mul_le_mul hi1 (le_refl M)
    have h2 : (i.val + 1) * M = i.val * M + M := by ring
    linarith
  -- It sits at x on the old cycle.
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  -- It survives every wheel:
  · unfold survives at hsx ⊢
    obtain ⟨h2x, h3x, hWx⟩ := hsx
    refine ⟨?_, ?_, ?_⟩
    -- not 2 (which divides M, so would divide x),
    · intro h
      exact h2x (dvd_of_dvd_lift (dvd_trans (by norm_num : (2 : Nat) ∣ 6) h6) h)
    -- not 3 (likewise),
    · intro h
      exact h3x (dvd_of_dvd_lift (dvd_trans (by norm_num : (3 : Nat) ∣ 6) h6) h)
    -- and for the other wheels:
    · intro q hq hdvd
      rcases Finset.mem_insert.mp hq with hqa | hqW
      -- the new wheel a leaves it on slot 1, not 0;
      · rw [hqa] at hdvd
        have hzero : lift_slot a M x i = 0 := (lift_slot_eq_zero_iff a M x i).mpr hdvd
        rw [hi] at hzero
        exact one_ne_zero hzero
      -- an old wheel divides M, so would divide x.
      · exact hWx q hqW (dvd_of_dvd_lift (hWM q hqW) hdvd)

/-- **Key.** Two different survivors exist in every such cycle, built wheel by wheel. -/
private theorem two_survivors (W : Finset Nat) :
    (∀ q ∈ W, q.Prime ∧ 5 ≤ q) →
    ∃ x y, x < 6 * ∏ p ∈ W, p ∧ y < 6 * ∏ p ∈ W, p ∧ x ≠ y ∧
      survives W x ∧ survives W y := by
  -- Add the wheels one at a time.
  induction W using Finset.induction with
  -- No wheels: in the cycle of 6, the positions 1 and 5 both survive 2 and 3.
  | empty =>
    intro _
    rw [Finset.prod_empty]
    refine ⟨1, 5, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · unfold survives
      exact ⟨by decide, by decide, by simp⟩
    · unfold survives
      exact ⟨by decide, by decide, by simp⟩
  -- Adding a wheel a (prime, at least 5).
  | @insert a W ha ih =>
    intro hW
    have ha' := hW a (Finset.mem_insert_self a W)
    have hW' : ∀ q ∈ W, q.Prime ∧ 5 ≤ q := fun q hq => hW q (Finset.mem_insert_of_mem hq)
    -- The old cycle has two different survivors x and y.
    obtain ⟨x, y, hx, hy, hxy, hsx, hsy⟩ := ih hW'
    -- 6 divides the old cycle,
    have h6 : 6 ∣ 6 * ∏ p ∈ W, p := Nat.dvd_mul_right 6 _
    -- and so does every old wheel.
    have hWM : ∀ q ∈ W, q ∣ 6 * ∏ p ∈ W, p := fun q hq =>
      Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun p => p) hq) 6
    -- a does not divide the old cycle:
    have haM : ¬ a ∣ 6 * ∏ p ∈ W, p := by
      have hap := ha'.1
      -- a is not 2 or 3,
      have ha2 : a ≠ 2 := by have := ha'.2; omega
      have ha3 : a ≠ 3 := by have := ha'.2; omega
      -- so it shares no factor with 6,
      have hc2 : Nat.Coprime a 2 := (Nat.coprime_primes hap Nat.prime_two).mpr ha2
      have hc3 : Nat.Coprime a 3 := (Nat.coprime_primes hap Nat.prime_three).mpr ha3
      have hc6 : Nat.Coprime a 6 := Nat.Coprime.mul_right hc2 hc3
      -- nor with the product of the other wheels (different primes),
      have hcW : Nat.Coprime a (∏ p ∈ W, p) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hne : a ≠ p := fun h => ha (by rw [h]; exact hp)
        exact (Nat.coprime_primes hap (hW' p hp).1).mpr hne
      -- hence none with their product.
      exact (Nat.Prime.coprime_iff_not_dvd hap).mp (Nat.Coprime.mul_right hc6 hcW)
    -- Lift x and y to survivors of the new cycle (lemma above).
    obtain ⟨i, hxlt, hxmod, hsx'⟩ := lift_survivor W a _ x ha'.1 haM h6 hWM hx hsx
    obtain ⟨j, hylt, hymod, hsy'⟩ := lift_survivor W a _ y ha'.1 haM h6 hWM hy hsy
    -- The new cycle is 6 × a × (old product).
    rw [Finset.prod_insert ha]
    have hcyc : 6 * (a * ∏ p ∈ W, p) = a * (6 * ∏ p ∈ W, p) := by ring
    rw [hcyc]
    -- The lifts are different, since they sit at x and y on the old cycle.
    refine ⟨_, _, hxlt, hylt, ?_, hsx', hsy'⟩
    intro heq
    apply hxy
    rw [← hxmod, ← hymod, heq]

/-- The claim `two_survivors_persist`: it is exactly the lemma above. -/
theorem two_survivors_persist_holds : two_survivors_persist :=
  two_survivors

/-! ## Two survivors, one safe spot -/

/-- The claim `pigeonhole_primes_unbounded`. -/
theorem pigeonhole_primes_unbounded_holds : pigeonhole_primes_unbounded := by
  intro limit
  -- Suppose every prime were below the limit.
  by_contra hcon
  push Not at hcon
  -- Use the wheels from 5 up to the limit.
  have hW : ∀ q ∈ (Finset.range limit).filter (fun q => q.Prime ∧ 5 ≤ q),
      q.Prime ∧ 5 ≤ q := fun q hq => (Finset.mem_filter.mp hq).2
  -- Their cycle has two different survivors x and y.
  obtain ⟨x, y, _, _, hxy, hsx, hsy⟩ := two_survivors _ hW
  -- But any survivor must be 1:
  have hone : ∀ z, survives ((Finset.range limit).filter (fun q => q.Prime ∧ 5 ≤ q)) z →
      z = 1 := by
    intro z hz
    unfold survives at hz
    obtain ⟨h2, h3, hWz⟩ := hz
    -- otherwise its smallest prime factor is a prime below the limit;
    by_contra hz1
    have hp := Nat.minFac_prime hz1
    have hpd := Nat.minFac_dvd z
    have hplt := hcon _ hp
    -- it is not 2,
    by_cases hp2 : z.minFac = 2
    · rw [hp2] at hpd
      exact h2 hpd
    -- not 3,
    by_cases hp3 : z.minFac = 3
    · rw [hp3] at hpd
      exact h3 hpd
    -- not 4 (4 is not prime),
    have hp4 : z.minFac ≠ 4 := fun h => by
      rw [h] at hp
      norm_num at hp
    -- so it is at least 5 and is one of the wheels, which the survivor avoids. Contradiction.
    have h5 : 5 ≤ z.minFac := by
      have := hp.two_le
      omega
    exact hWz _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hplt, hp, h5⟩) hpd
  -- So x = 1 = y, contradicting x ≠ y.
  exact hxy ((hone x hsx).trans (hone y hsy).symm)

end RNS.PigeonholeWheel

#print axioms RNS.PigeonholeWheel.one_closed_copy_holds
#print axioms RNS.PigeonholeWheel.open_copies_holds
#print axioms RNS.PigeonholeWheel.two_survivors_persist_holds
#print axioms RNS.PigeonholeWheel.pigeonhole_primes_unbounded_holds
