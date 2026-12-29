/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.PileUpLock.Conclusions
import RNSSolutions.Shared.GcdFacts
import Mathlib.Tactic

/-!
# Proofs for PileUpLock

* Pack together: each pack speed times `k` is a multiple of `m` exactly when the
  greatest common factor of those products is; that factor is the greatest
  common factor of the speeds times `k` (`Finset.gcd_mul_right'`).
* Locked: the target's speed times `k` is then a multiple of `m` too.
* Freed: with the greatest common factor `g` of the pack written as `d * e`,
  where `d` is the greatest common factor of `g` and the target speed `u`, the
  target's spots at the times `k / |g|` are the multiples of `d`, and Bézout's
  identity reaches any of them. Taking `e / 2` of them lands the target between
  a third and two thirds of a lap. If every pack speed is 0 the pack never moves,
  and the time `u / (2 u²)` puts the target at half a lap.
-/

namespace RNS.PileUpLock

open RNS.LonelyRunner

/-- The claim `pack_together_iff`. -/
theorem pack_together_iff_holds : pack_together_iff := by
  intro ι P sp m k
  -- Two directions.
  constructor
  -- If the denominator divides each speed × numerator, it divides their greatest common factor,
  · intro h
    have h1 : (m : ℤ) ∣ P.gcd (fun i => sp i * k) := Finset.dvd_gcd h
    -- which is (greatest common factor of the speeds) × numerator.
    exact dvd_trans h1 (Finset.gcd_mul_right' P sp k).dvd
  -- Conversely, each speed × numerator is a multiple of (greatest common factor) × numerator.
  · intro h i hi
    exact dvd_trans h (mul_dvd_mul_right (Finset.gcd_dvd (f := sp) hi) k)

/-- The claim `locked_never_separated`. -/
theorem locked_never_separated_holds : locked_never_separated := by
  intro ι P sp u m k hpack hgu
  -- The pack together means the denominator divides g × numerator (claim above);
  have hg : (m : ℤ) ∣ P.gcd sp * k := (pack_together_iff_holds ι P sp m k).mp hpack
  -- the target's speed is a multiple of g, so the denominator divides its speed × numerator too.
  exact dvd_trans hg (mul_dvd_mul_right hgu k)

/-- **Key.** If the pack's greatest common factor `g` is not 0 and does not divide the target's speed,
some moment has the pack at the start and the target at least a third of a lap away. -/
private theorem frees_of_gcd_ne_zero {ι : Type} (P : Finset ι) (sp : ι → ℤ) (u : ℤ)
    (hg0 : P.gcd sp ≠ 0) (hgu : ¬ P.gcd sp ∣ u) :
    ∃ m : ℕ, ∃ k : ℤ, 0 < m ∧ (∀ i ∈ P, (m : ℤ) ∣ sp i * k) ∧ far 3 m (u * k) := by
  -- Call the factor g.
  set g := P.gcd sp with hgdef
  -- Its size is D × E with E at least 2 (D the greatest common factor of g and the target's
  -- speed), and a multiplier A brings the target to any multiple of D (Bézout).
  obtain ⟨D, E, A, hDpos, hE2, habs, hA⟩ := GcdFacts.gcd_split_of_not_dvd hg0 hgu
  -- Let c = E/2 rounded down.
  set c : ℤ := E / 2 with hc
  -- c is at least 1, and c/E and (E − c)/E are both at least a third.
  have hc0 : 1 ≤ c := by omega
  have hc1 : E ≤ 3 * c := by omega
  have hc2 : E ≤ 3 * (E - c) := by omega
  have hcE : c < E := by omega
  -- Use denominator |g| and numerator A × c.
  refine ⟨g.natAbs, A * c, Int.natAbs_pos.mpr hg0, ?_, ?_⟩
  -- Each pack speed is a multiple of g, so the pack is at the start.
  · intro i hi
    rw [Int.natCast_natAbs]
    exact dvd_mul_of_dvd_left ((abs_dvd g (sp i)).mpr (Finset.gcd_dvd (f := sp) hi)) _
  -- The target's position: u × A × c = c × D + |g| × (a whole number),
  · have hm : ((g.natAbs : ℕ) : ℤ) = D * E := by rw [Int.natCast_natAbs, habs]
    obtain ⟨t, ht⟩ := hA c
    rw [habs] at ht
    -- and 0 ≤ c × D < D × E = |g|,
    have hcD : 0 ≤ c * D := mul_nonneg (by omega) hDpos.le
    have hcDlt : c * D < D * E := by nlinarith
    -- so its remainder on |g| is exactly c × D.
    have hmod : (u * (A * c)) % (D * E) = c * D := by
      rw [ht, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt hcD hcDlt
    -- "Far" then reduces to c ≥ E/3 and E − c ≥ E/3, shown above.
    unfold far
    rw [hm, hmod]
    constructor
    · push_cast; nlinarith
    · push_cast; nlinarith

/-- The claim `pile_up_frees_iff`. -/
theorem pile_up_frees_iff_holds : pile_up_frees_iff := by
  intro ι P sp u
  -- Two directions.
  constructor
  -- If such a moment exists, the target's speed cannot be a multiple of g:
  · rintro ⟨m, k, hm, hpack, hfar⟩ hgu
    -- otherwise the target is at the start whenever the pack is (claim above),
    have h0 := Int.emod_eq_zero_of_dvd (locked_never_separated_holds ι P sp u m k hpack hgu)
    -- contradicting "at least a third of a lap away".
    have h1 := hfar.1
    rw [h0] at h1
    have : (0 : ℤ) < m := by exact_mod_cast hm
    linarith
  -- Conversely, suppose the target's speed is not a multiple of g.
  · intro hgu
    -- Two cases: g = 0 or not.
    by_cases hg0 : P.gcd sp = 0
    · -- every pack speed is 0: the pack stays at the start
      -- The target's speed is not 0 (0 is a multiple of everything).
      have hu : u ≠ 0 := by
        rintro rfl
        exact hgu (dvd_zero _)
      -- Every pack speed is 0.
      have hall : ∀ i ∈ P, sp i = 0 := Finset.gcd_eq_zero_iff.mp hg0
      -- Use denominator 2u² and numerator u: the pack stays at 0,
      have hpos : 0 < u.natAbs := Int.natAbs_pos.mpr hu
      refine ⟨u.natAbs * u.natAbs * 2, u, Nat.mul_pos (Nat.mul_pos hpos hpos) (by norm_num), ?_, ?_⟩
      -- and the target sits at u² out of 2u², exactly half a lap away.
      · intro i hi
        rw [hall i hi, zero_mul]
        exact dvd_zero _
      · have hc : ((u.natAbs * u.natAbs * 2 : ℕ) : ℤ) = u * u * 2 := by
          push_cast
          rw [abs_mul_abs_self]
        have huu : 0 < u * u := mul_self_pos.mpr hu
        have hmod : (u * u) % (u * u * 2) = u * u :=
          Int.emod_eq_of_lt (le_of_lt huu) (by linarith)
        unfold far
        rw [hc, hmod]
        constructor <;> push_cast <;> linarith
    -- g not 0: the lemma above.
    · exact frees_of_gcd_ne_zero P sp u hg0 hgu

/-- **Corollary: the pile-up at a shared point.** Measuring every speed relative to any whole-number
speed `a`: some moment has the whole pack together at one point and the target at least a third of a
lap from it exactly when the target's relative speed is not a multiple of the greatest common factor
of the pack's relative speeds. This is `pile_up_frees_iff` with every speed shifted by `a`. -/
theorem shared_point_pile_up {ι : Type} (P : Finset ι) (sp : ι → ℤ) (a u : ℤ) :
    (∃ m : ℕ, ∃ k : ℤ, 0 < m ∧ (∀ i ∈ P, (m : ℤ) ∣ (sp i - a) * k) ∧ far 3 m ((u - a) * k)) ↔
      ¬ P.gcd (fun i => sp i - a) ∣ (u - a) :=
  pile_up_frees_iff_holds ι P (fun i => sp i - a) (u - a)

end RNS.PileUpLock

#print axioms RNS.PileUpLock.pack_together_iff_holds
#print axioms RNS.PileUpLock.locked_never_separated_holds
#print axioms RNS.PileUpLock.pile_up_frees_iff_holds
#print axioms RNS.PileUpLock.shared_point_pile_up
