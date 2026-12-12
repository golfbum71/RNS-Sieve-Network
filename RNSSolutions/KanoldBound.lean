/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.KanoldBound.Conclusions
import Mathlib.Tactic

/-!
# Proofs for KanoldBound

Built clean by `lake build RNSSolutions` on 2026-11-22 (standard axioms only). Kanold's bound itself (`stretch_holds_survivor`) stays cited.

Progressions: multiply the progression by an inverse of its step on the
combined cycle of the wheels. That turns it into a stretch of consecutive
numbers, and a survivor of the stretch pulls back to a survivor of the
progression, because each wheel divides a progression term only if it divides
the matching number of the stretch.

Adding a wheel: of the first two numbers of the stretch, one is not divisible
by the new wheel. The progression that starts there and steps by the new wheel
has `L` terms inside the stretch, none of them divisible by the new wheel, and
by the progression form one of them survives the old wheels.
-/

namespace RNS.KanoldBound

/-- The claim `progression_holds_survivor`: evenly spaced runs behave like runs of consecutive
numbers. -/
theorem progression_holds_survivor_holds : progression_holds_survivor := by
  -- Take the wheels, the run length, a start `a` and a spacing `d` no wheel divides.
  intro W hW L hL a d hd
  -- The cycle (product of the wheels) is not zero.
  have hP0 : (∏ q ∈ W, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hW q hq).ne_zero
  haveI : NeZero (∏ q ∈ W, q) := ⟨hP0⟩
  -- The spacing shares no factor with the cycle, since no wheel divides it.
  have hc : Nat.Coprime d (∏ q ∈ W, q) := by
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (hW q hq)).mpr (hd q hq))
  -- So the spacing has an inverse on the cycle; let `u` be that inverse as a whole number.
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = (((ZMod.unitOfCoprime d hc)⁻¹ : (ZMod (∏ q ∈ W, q))ˣ) :
      ZMod (∏ q ∈ W, q)).val := ⟨_, rfl⟩
  -- That is, d × u leaves remainder 1 on the cycle.
  have hdu : (d * u) % (∏ q ∈ W, q) = 1 % (∏ q ∈ W, q) := by
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, hu, ZMod.natCast_zmod_val, Nat.cast_one,
      ← ZMod.coe_unitOfCoprime d hc, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  -- Apply the hypothesis to the consecutive run starting at u × a: some term u × a + i is a
  -- survivor.
  obtain ⟨i, hi, hsurv⟩ := hL (u * a)
  -- Claim: then the i-th term a + i × d of the spaced run is a survivor. Suppose a wheel `q`
  -- divided it.
  refine ⟨i, hi, fun q hq hdiv => hsurv q hq ?_⟩
  -- `q` divides the cycle,
  have hqP : q ∣ ∏ q ∈ W, q := Finset.dvd_prod_of_mem (fun q => q) hq
  -- so d × u leaves remainder 1 on `q` as well.
  have hmod : d * u ≡ 1 [MOD q] := by
    unfold Nat.ModEq
    rw [← Nat.mod_mod_of_dvd (d * u) hqP, hdu, Nat.mod_mod_of_dvd 1 hqP]
  -- Hence u × a + i × (d × u) and u × a + i leave the same remainder on `q`.
  have h2 : u * a + i * (d * u) ≡ u * a + i * 1 [MOD q] := (hmod.mul_left i).add_left (u * a)
  -- But u × a + i × (d × u) = u × (a + i × d), which `q` divides.
  have h3 : q ∣ u * a + i * (d * u) := by
    have e : u * a + i * (d * u) = u * (a + i * d) := by ring
    rw [e]
    exact Dvd.dvd.mul_left hdiv u
  -- So `q` divides u × a + i, contradicting that it was a survivor.
  rw [mul_one] at h2
  exact Nat.modEq_zero_iff_dvd.mp (h2.symm.trans (Nat.modEq_zero_iff_dvd.mpr h3))

/-- The claim `add_wheel_stretch`, from `progression_holds_survivor`. -/
theorem add_wheel_stretch_step (h : progression_holds_survivor) : add_wheel_stretch := by
  -- Take the old wheels, the old run length `L`, the new prime wheel `r`, and a starting point `x`.
  intro W hW L hL r hr hrW x
  -- The old run length is at least 1 (a survivor exists in it).
  have hL1 : 1 ≤ L := by
    obtain ⟨i, hi, _⟩ := hL 0
    omega
  -- One of x and x + 1 is not a multiple of `r` (call the offset `s`):
  obtain ⟨s, hs0, hs⟩ : ∃ s, s ≤ 1 ∧ ¬ r ∣ x + s := by
    -- if `r` divides x, it cannot also divide x + 1, since then it would divide 1.
    by_cases h0 : r ∣ x
    · refine ⟨1, le_rfl, fun h1 => ?_⟩
      have h01 : r ∣ 1 := (Nat.dvd_add_iff_right h0).mpr h1
      exact hr.one_lt.ne' (Nat.dvd_one.mp h01)
    -- otherwise x itself works.
    · exact ⟨0, Nat.zero_le _, by simpa using h0⟩
  -- No old wheel divides the new prime `r` (they are different primes).
  have hd : ∀ q ∈ W, ¬ q ∣ r := by
    intro q hq hqr
    have e := (Nat.prime_dvd_prime_iff_eq (hW q hq) hr).mp hqr
    exact hrW (e ▸ hq)
  -- Apply the evenly spaced version with start x + s and spacing `r`: some term x + s + i × r
  -- survives the old wheels.
  obtain ⟨i, hi, hsurv⟩ := h W hW L hL (x + s) r hd
  -- That term is the survivor we want.
  refine ⟨s + i * r, ?_, ?_⟩
  -- It lies within the new run length, since i is at most L − 1.
  · have hir : i * r ≤ (L - 1) * r := Nat.mul_le_mul_right r (by omega)
    have hcomm : (L - 1) * r = r * (L - 1) := Nat.mul_comm _ _
    omega
  -- And no wheel divides it:
  · intro q hq
    rw [Finset.mem_insert] at hq
    rcases hq with hqr | hq
    -- the new wheel `r` does not, since x + s is not a multiple of `r` and i × r is;
    · rw [hqr]
      intro hdiv
      rw [← add_assoc, add_comm] at hdiv
      exact hs ((Nat.dvd_add_iff_right (dvd_mul_left r i)).mpr hdiv)
    -- and the old wheels do not, by choice of i.
    · rw [← add_assoc]
      exact hsurv q hq

/-- The claim `add_wheel_stretch`, proved outright by plugging in the claim above. -/
theorem add_wheel_stretch_holds : add_wheel_stretch :=
  add_wheel_stretch_step progression_holds_survivor_holds

end RNS.KanoldBound

#print axioms RNS.KanoldBound.progression_holds_survivor_holds
#print axioms RNS.KanoldBound.add_wheel_stretch_holds
