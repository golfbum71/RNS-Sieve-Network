/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.BrunTwinCount.Conclusions
import RNSNetwork.Nodes.PatternUpperBound.Conclusions
import RNSSolutions.Shared.SurvivorFacts
import Mathlib.Tactic.Linarith

/-!
# Proofs for BrunTwinCount

Imports claims only, never other nodes' proofs.

* `shift_multiples_count` is a step from `PatternUpperBound.pattern_multiples_count`, the same
  count for any set of linear forms: here the forms are `m` and `m + c`. A prime wheel blocks one
  position (the residue 0) when it divides `c`, and two (0 and minus `c`) otherwise, which is
  `shift_rho`. At `c = 0` the two forms are one form, `m`; for prime wheels the product divides
  `m · m` exactly when it divides `m`, and every wheel blocks one position.
* `twin_multiples_count` is a step from `shift_multiples_count` at `c = 2`: a prime wheel divides
  2 exactly when it is 2.

The special counts are kept as claims because `BrunTwinBound` and `SelbergTwinRails` use them with
the explicit root count (`twin_rho`, `shift_rho`) rather than the blocked counts of a set of forms.
-/

namespace RNS.BrunTwinCount

open RNS.PatternUpperBound RNS.BadWheels

/-! ### The forms m and m + c -/

/-- **Routine.** The single form `m` has value `m`. -/
private theorem pattern_value_zero (m : ℕ) : pattern_value {(1, 0)} m = m := by
  simp only [pattern_value, Finset.prod_singleton, one_mul, add_zero]

/-- **Routine.** For `c ≠ 0` the forms `m` and `m + c` have product `m (m + c)`. -/
private theorem pattern_value_shift (c m : ℕ) (hc : c ≠ 0) :
    pattern_value {(1, 0), (1, c)} m = m * (m + c) := by
  rw [pattern_value, Finset.prod_pair (fun h => hc (Prod.mk.inj h).2.symm)]
  simp only [one_mul, add_zero]

/-- **Routine.** The form `m` is blocked by a wheel at one position, the residue 0. -/
private theorem blocked_count_zero (p : ℕ) (hp : 0 < p) : blocked_count {(1, 0)} p = 1 := by
  unfold blocked_count blocked
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, exists_eq_left, one_mul,
    add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    rwa [Nat.mod_eq_of_lt h1] at h2
  · rintro rfl
    exact ⟨hp, Nat.zero_mod p⟩

/-- **Routine.** For `c ≠ 0` the forms `m` and `m + c` are blocked by a wheel at one position
(the residue 0) when it divides `c`, and at two (0 and minus `c`) otherwise. -/
private theorem blocked_count_shift (p c : ℕ) (hp : 0 < p) (hc : c ≠ 0) :
    blocked_count {(1, 0), (1, c)} p = if p ∣ c then 1 else 2 := by
  have hk : c % p < p := Nat.mod_lt _ hp
  -- Below p, the residue of r + c is 0 exactly when r + (c mod p) is 0 or p.
  have key : ∀ r < p, ((r + c) % p = 0 ↔ r + c % p = 0 ∨ r + c % p = p) := by
    intro r hr
    rw [Nat.add_mod, Nat.mod_eq_of_lt hr]
    generalize c % p = k at hk ⊢
    by_cases h : r + k < p
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  unfold blocked_count blocked
  by_cases h0 : c % p = 0
  -- The wheel divides c: only the residue 0.
  · rw [if_pos (Nat.dvd_of_mod_eq_zero h0), Finset.card_eq_one]
    generalize c % p = k at hk key h0
    refine ⟨0, ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, one_mul, add_zero]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · rwa [Nat.mod_eq_of_lt h1] at h2
      · have := (key r h1).mp h2
        omega
    · rintro rfl
      exact ⟨hp, Or.inl (Nat.zero_mod p)⟩
  -- It does not: the residues 0 and p − (c mod p), which differ.
  · rw [if_neg (fun h => h0 (Nat.mod_eq_zero_of_dvd h)), Finset.card_eq_two]
    generalize c % p = k at hk key h0
    refine ⟨0, p - k, by omega, ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, one_mul, add_zero]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · left
        rwa [Nat.mod_eq_of_lt h1] at h2
      · right
        have := (key r h1).mp h2
        omega
    · rintro (rfl | rfl)
      · exact ⟨hp, Or.inl (Nat.zero_mod p)⟩
      · exact ⟨by omega, Or.inr ((key _ (by omega)).mpr (Or.inr (by omega)))⟩

/-! ### The counts -/

/-- The claim `shift_multiples_count`, from `PatternUpperBound.pattern_multiples_count` with the
forms `m` and `m + c`. -/
theorem shift_multiples_count_step (h : pattern_multiples_count) : shift_multiples_count := by
  intro D c N hD
  rcases Nat.eq_zero_or_pos c with rfl | hc
  -- c = 0: the one form m; the product of prime wheels divides m · m exactly when it divides m.
  · have hrho : shift_rho 0 D = pattern_rho {(1, 0)} D := by
      unfold shift_rho pattern_rho
      exact Finset.prod_congr rfl fun p hp => by
        rw [if_pos (dvd_zero p), blocked_count_zero p (hD p hp).pos]
    have hfilt : (Finset.Ioc 0 N).filter (fun m => D.prod id ∣ m * (m + 0)) =
        (Finset.Ioc 0 N).filter (fun m => D.prod id ∣ pattern_value {(1, 0)} m) :=
      Finset.filter_congr fun m _ => by
        rw [pattern_value_zero, RNS.SurvivorFacts.prod_dvd_iff hD,
          RNS.SurvivorFacts.prod_dvd_iff hD]
        exact forall₂_congr fun q hq => by rw [add_zero, (hD q hq).dvd_mul, or_self]
    rw [hfilt, hrho]
    exact h {(1, 0)} D N hD
  -- c ≠ 0: the two forms m and m + c.
  · have hrho : shift_rho c D = pattern_rho {(1, 0), (1, c)} D := by
      unfold shift_rho pattern_rho
      exact Finset.prod_congr rfl fun p hp =>
        (blocked_count_shift p c (hD p hp).pos hc.ne').symm
    have hfilt : (Finset.Ioc 0 N).filter (fun m => D.prod id ∣ m * (m + c)) =
        (Finset.Ioc 0 N).filter (fun m => D.prod id ∣ pattern_value {(1, 0), (1, c)} m) :=
      Finset.filter_congr fun m _ => by rw [pattern_value_shift c m hc.ne']
    rw [hfilt, hrho]
    exact h {(1, 0), (1, c)} D N hD

/-- **Routine.** For prime wheels the twin root count is the root count at shift 2: a prime
divides 2 exactly when it is 2. -/
theorem twin_rho_eq_shift_rho (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    twin_rho D = shift_rho 2 D :=
  Finset.prod_congr rfl fun p hp => by
    simp only [Nat.prime_dvd_prime_iff_eq (hD p hp) Nat.prime_two]

/-- The claim `twin_multiples_count`, from `shift_multiples_count` at shift 2. -/
theorem twin_multiples_count_step (h : shift_multiples_count) : twin_multiples_count := by
  intro D N hD
  rw [twin_rho_eq_shift_rho D hD]
  exact h D 2 N hD

end RNS.BrunTwinCount

#print axioms RNS.BrunTwinCount.shift_multiples_count_step
#print axioms RNS.BrunTwinCount.twin_multiples_count_step
