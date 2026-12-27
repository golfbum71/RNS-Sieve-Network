/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import RNSNetwork.Vocabulary
import RNSNetwork.Nodes.MertensTauCeti.Conclusions
import RNSNetwork.Nodes.MertensThird.Conclusions
import RNSNetwork.Nodes.AdmissibleTuplesTauCeti.Conclusions
import RNSNetwork.Nodes.BrunTwinCount.Conclusions
import RNSNetwork.Nodes.DudekJohnston.Conclusions
import RNSNetwork.Nodes.BrocardPhases.Conclusions
import RNSNetwork.Nodes.BrocardPrediction.Conclusions
import RNSNetwork.Nodes.TwinSquareWindow.Conclusions
import RNSNetwork.Nodes.TwinIndexForms.Conclusions
import RNSNetwork.Nodes.GallagherLocal.Conclusions
import RNSNetwork.Nodes.PileUpLock.Conclusions
import RNSNetwork.Nodes.CollatzLaws.Conclusions

/-!
# Links between definitions that exist twice

Some objects are defined in more than one place: once in the network's own
words and once copied word for word from an outside project (Tau Ceti, PNT+,
Mathlib), or once in the shared Vocabulary and once inside a node. Lean cannot
see that two such definitions mean the same thing unless that is proved. This
file proves it, so a reader (and every later node) can move between the two
spellings with no doubt left.

Each link says where the two definitions agree and, where they differ, the
case that tells them apart. A few small worked cases at the end pin down
definitions that no claim ever exercised.

The independent reviews of 2026-12-27 asked for each of these. This file is
not a node and draws no arrows; it imports claims files only.
-/

namespace RNS.DefinitionLinks

open Filter Topology

/-! ## Mertens' third theorem: the Tau Ceti copy and the PNT+ copy -/

/-- Mathlib's "primes up to `n`" is the network's wheel set below `n + 1`. -/
theorem primesLE_eq_active_primes (n : ℕ) : Nat.primesLE n = active_primes (n + 1) := rfl

/-- **Link.** The two copies of Mertens' third theorem are the same statement:
`MertensTauCeti.mertens_third_limit` (Tau Ceti, over `Nat.primesLE ⌊x⌋₊`, with
`1 - p⁻¹`) and `MertensThird.mertens_third` (PNT+, over the wheels below
`⌊x⌋₊ + 1`, with `1 - 1/p`). Either source can stand in for the other. -/
theorem mertens_tauceti_iff_pnt :
    RNS.MertensTauCeti.mertens_third_limit ↔ RNS.MertensThird.mertens_third := by
  unfold RNS.MertensTauCeti.mertens_third_limit RNS.MertensThird.mertens_third
    RNS.MertensThird.survivor_share
  simp only [one_div, primesLE_eq_active_primes]

/-! ## Admissibility: Tau Ceti's definition and the network's -/

/-- **Link.** Tau Ceti's `IsAdmissible` (every prime wheel has a position no
offset lands on) is the network's `is_admissible` (every prime wheel has fewer
covered positions than its size). -/
theorem tauceti_admissible_iff (H : Finset ℕ) :
    RNS.AdmissibleTuplesTauCeti.IsAdmissible H ↔ is_admissible H := by
  unfold RNS.AdmissibleTuplesTauCeti.IsAdmissible is_admissible w
  refine forall_congr' fun p => imp_congr_right fun hp => ?_
  have hp0 : 0 < p := hp.pos
  -- The covered positions all lie below the wheel size.
  have hsub : H.image (fun t => t % p) ⊆ Finset.range p := by
    intro x hx
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp0)
  constructor
  · -- A free position `a` keeps its remainder out of the covered set.
    rintro ⟨a, ha⟩
    have hnot : a % p ∉ H.image (fun t => t % p) := by
      intro hx
      obtain ⟨h, hh, he⟩ := Finset.mem_image.mp hx
      exact ha h hh (show h % p = a % p from he)
    have hsub' : H.image (fun t => t % p) ⊆ (Finset.range p).erase (a % p) := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun e => hnot (e ▸ hx), hsub hx⟩
    have hle := Finset.card_le_card hsub'
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.mod_lt _ hp0)),
      Finset.card_range] at hle
    omega
  · -- Fewer covered positions than the wheel size leave one position free.
    intro hlt
    obtain ⟨a, ha, hna⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := H.image (fun t => t % p)) (t := Finset.range p) (by rwa [Finset.card_range])
    refine ⟨a, fun h hh he => hna ?_⟩
    have he' : h % p = a % p := he
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha)] at he'
    exact Finset.mem_image.mpr ⟨h, hh, he'⟩

/-- **Link.** Mathlib's primorial of `m` (the primes up to and including `m`)
is the network's combined cycle for the wheels below `m + 1`. -/
theorem primorial_eq_primorial_modulus (m : ℕ) : primorial m = primorial_modulus (m + 1) := rfl

/-! ## The twin roots and the shifted roots in `BrunTwinCount` -/

/-- **Link.** For prime wheels the twin root count is the shifted root count
at shift 2: one root at the wheel 2 (the only prime dividing 2), two elsewhere. -/
theorem twin_rho_eq_shift_rho_two (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    RNS.BrunTwinCount.twin_rho D = RNS.BrunTwinCount.shift_rho 2 D := by
  unfold RNS.BrunTwinCount.twin_rho RNS.BrunTwinCount.shift_rho
  refine Finset.prod_congr rfl fun p hp => ?_
  have hiff : p ∣ 2 ↔ p = 2 := Nat.prime_dvd_prime_iff_eq (hD p hp) Nat.prime_two
  by_cases h : p = 2
  · subst h; simp
  · have hn : ¬ p ∣ 2 := fun hd => h (hiff.mp hd)
    simp [h, hn]

/-- **Where they differ.** On a set holding the non-prime 1 the two counts
part: 1 is not 2, but 1 divides 2. -/
theorem twin_rho_ne_shift_rho_at_one :
    RNS.BrunTwinCount.twin_rho {1} ≠ RNS.BrunTwinCount.shift_rho 2 {1} := by
  simp [RNS.BrunTwinCount.twin_rho, RNS.BrunTwinCount.shift_rho]

/-! ## Counting prime factors with repeats -/

/-- **Link.** `DudekJohnston.primeOmega` is Mathlib's `cardFactors`
(the number of prime factors counted with repeats). -/
theorem primeOmega_eq_cardFactors (n : ℕ) :
    RNS.DudekJohnston.primeOmega n = ArithmeticFunction.cardFactors n := by
  rw [ArithmeticFunction.cardFactors_apply]
  rfl

/-! ## The wheel sets of the Brocard nodes -/

/-- **Link.** `BrocardPhases.small_primes p` (primes up to `p`) is the
Vocabulary's wheels below `p + 1`. -/
theorem small_primes_eq_active_primes (p : ℕ) :
    RNS.BrocardPhases.small_primes p = active_primes (p + 1) := rfl

/-- **Link.** `BrocardPhases.wheels p` (the primes from 5 up to `p`) is
`BrocardPrediction.wheels_below (p + 1)`. -/
theorem wheels_eq_wheels_below (p : ℕ) :
    RNS.BrocardPhases.wheels p = RNS.BrocardPrediction.wheels_below (p + 1) := by
  ext r
  simp only [RNS.BrocardPhases.wheels, RNS.BrocardPhases.small_primes,
    RNS.BrocardPrediction.wheels_below, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h3, h2, hr, hp⟩
    refine ⟨hr, hp, ?_⟩
    have h2le := hp.two_le
    have h4 : r ≠ 4 := by
      rintro rfl
      exact absurd hp (by norm_num)
    omega
  · rintro ⟨hr, hp, h5⟩
    exact ⟨by omega, by omega, hr, hp⟩

/-! ## `TwinSquareWindow` against the Vocabulary and `TwinIndexForms` -/

/-- **Link.** `open_upto p n` (no prime up to `p` divides `n`) is the
negation of the Vocabulary's `legendre_blocked p n`. -/
theorem open_upto_iff_not_blocked (p n : ℕ) :
    RNS.TwinSquareWindow.open_upto p n ↔ ¬ legendre_blocked p n := by
  unfold RNS.TwinSquareWindow.open_upto legendre_blocked
  constructor
  · rintro h ⟨q, hq, hqp, hd⟩
    exact h q hq hqp hd
  · intro h q hq hqp hd
    exact h ⟨q, hq, hqp, hd⟩

/-- **Link.** For a prime `p`, `next_prime_after p q` is the Vocabulary's
`consecutive_primes p q`. (`next_prime_after` does not ask `p` to be prime;
that is the only difference.) -/
theorem next_prime_after_iff (p q : ℕ) (hp : p.Prime) :
    RNS.TwinSquareWindow.next_prime_after p q ↔ consecutive_primes p q := by
  unfold RNS.TwinSquareWindow.next_prime_after consecutive_primes
  constructor
  · rintro ⟨hq, hpq, h⟩
    exact ⟨hp, hq, hpq, fun r hr h1 h2 => h r h1 h2 hr⟩
  · rintro ⟨-, hq, hpq, h⟩
    exact ⟨hq, hpq, fun r h1 h2 hr => h r hr h1 h2⟩

/-- **Link.** The two copies of the twin prime conjecture, in
`TwinSquareWindow` and `TwinIndexForms`, are the same statement. -/
theorem twin_prime_conjecture_copies :
    RNS.TwinSquareWindow.twin_prime_conjecture ↔ RNS.TwinIndexForms.twin_prime_conjecture :=
  Iff.rfl

/-! ## Gallagher's one-wheel factor and the singular series factor -/

/-- **Link.** For a nonempty pattern and a prime wheel, `GallagherLocal`'s
`one_wheel_factor` is the Vocabulary's `singular_series_factor`. (On the
empty pattern they part: 1 against the wheel size.) -/
theorem one_wheel_factor_eq (p : ℕ) (hp : p.Prime) (T : Finset ℕ) (hT : T.Nonempty) :
    RNS.GallagherLocal.one_wheel_factor p T = singular_series_factor T p := by
  unfold RNS.GallagherLocal.one_wheel_factor singular_series_factor
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
  obtain ⟨k, hk⟩ : ∃ k, T.card = k + 1 := ⟨T.card - 1, by have := hT.card_pos; omega⟩
  rw [hk, Nat.add_sub_cancel]
  rw [show (1 : ℝ) - 1 / (p : ℝ) = ((p : ℝ) - 1) / p by field_simp]
  rw [div_pow]
  field_simp <;> ring

/-! ## Worked cases for definitions no claim exercised -/

/-- **Check.** `PileUpLock.lonely_runner_upto` holds for fields of up to two
runners (at most one moving speed): with no moving runner any time works, and a
single speed `v` is exactly half a lap out at the time `1 / (2|v|)`. A version of
the definition that could never hold would fail here. -/
theorem lonely_runner_upto_one : RNS.PileUpLock.lonely_runner_upto 1 := by
  intro S h0 hc
  rcases Nat.lt_or_ge S.card 1 with h | h
  · have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS
    exact ⟨1, 0, by norm_num, by simp⟩
  · obtain ⟨v, rfl⟩ := (Finset.card_eq_one (s := S)).mp (by omega)
    have hv : v ≠ 0 := fun h => h0 (by simp [h])
    have hpos : 0 < v.natAbs := Int.natAbs_pos.mpr hv
    refine ⟨2 * v.natAbs, 1, by omega, ?_⟩
    intro u hu
    rw [Finset.mem_singleton] at hu
    subst hu
    -- The position of `u` at the time `1 / (2|u|)` is exactly `|u|`, half the lap.
    have hm : ((2 * u.natAbs : ℕ) : ℤ) = 2 * |u| := by simp [Int.natCast_natAbs]
    have habs : 0 < |u| := abs_pos.mpr hv
    have key : u * 1 % (2 * |u|) = |u| := by
      rw [mul_one]
      rcases lt_or_gt_of_ne hv with hneg | hposu
      · rw [abs_of_neg hneg]
        rw [← Int.add_emod_self (a := u) (b := 2 * -u)]
        rw [Int.emod_eq_of_lt (by linarith) (by linarith)]
        ring
      · rw [abs_of_pos hposu]
        exact Int.emod_eq_of_lt (by linarith) (by linarith)
    unfold RNS.PileUpLock.far
    rw [hm, key, Finset.card_singleton]
    push_cast
    constructor <;> linarith

/-- The Collatz shortcut map keeps a closed finite set closed under every number of steps. -/
private lemma iter_mem (S : Finset ℕ) (hS : ∀ y ∈ S, RNS.CollatzHub.syr y ∈ S) {x : ℕ}
    (hx : x ∈ S) (s : ℕ) : RNS.CollatzHub.syr^[s] x ∈ S := by
  induction s with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hS _ ih

/-- 0 stays at 0 under the shortcut map. -/
private lemma iter_zero (s : ℕ) : RNS.CollatzHub.syr^[s] 0 = 0 := by
  induction s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    decide

/-- **Check.** 1 is the pioneer of the peak 2 (its path is 1, 2, 1, 2, …, and 0 never
moves), so `CollatzLaws.IsPioneer` holds somewhere. -/
theorem one_pioneer_of_two : RNS.CollatzLaws.IsPioneer 1 2 := by
  refine ⟨⟨⟨1, by decide⟩, fun s => ?_⟩, fun y hy => ?_⟩
  · have := iter_mem {1, 2} (by decide) (x := 1) (by decide) s
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  · obtain rfl : y = 0 := by omega
    rintro ⟨⟨i, hi⟩, -⟩
    rw [iter_zero] at hi
    exact absurd hi (by decide)

/-- **Check.** 3 is the pioneer of the peak 8: its path is 3, 5, 8, 4, 2, 1, 2, …, and the
smaller starts 0, 1 and 2 never pass 2. -/
theorem three_pioneer_of_eight : RNS.CollatzLaws.IsPioneer 3 8 := by
  refine ⟨⟨⟨2, by decide⟩, fun s => ?_⟩, fun y hy => ?_⟩
  · have := iter_mem {3, 5, 8, 4, 2, 1} (by decide) (x := 3) (by decide) s
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  · rintro ⟨⟨i, hi⟩, -⟩
    interval_cases y
    · rw [iter_zero] at hi
      exact absurd hi (by decide)
    · have := iter_mem {1, 2} (by decide) (x := 1) (by decide) i
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega
    · have := iter_mem {1, 2} (by decide) (x := 2) (by decide) i
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega

/-- **Check.** 2 is not the pioneer of the peak 2: the smaller start 1 also peaks at 2. -/
theorem two_not_pioneer_of_two : ¬ RNS.CollatzLaws.IsPioneer 2 2 := by
  rintro ⟨-, h⟩
  exact h 1 (by norm_num) one_pioneer_of_two.1

end RNS.DefinitionLinks
