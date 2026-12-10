/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Bertrand
import RNSNetwork.Nodes.SquareRootShield.Conclusions
import RNSNetwork.Nodes.TwinSquareWindow.Conclusions

/-!
# Proofs for TwinSquareWindow

Imports claims only. Both claims are steps from
`SquareRootShield.square_root_shield`, taken as the hypothesis `h_shield`.

Open below the square: a prime factor at most the square root of `n` is either
a frozen wheel (ruled out) or at least `q`, whose square is above `n`.
Forward direction of the equivalence: a twin pair `t, t + 2` far out picks `p`,
the largest prime whose square is at most `t + 2` (Mathlib's `findGreatest`),
and `q`, the least prime above `p`; Bertrand's postulate puts a prime above the
bound below `√(t + 2)`, so `p` is beyond the bound too.
-/

namespace RNS.TwinSquareWindow

theorem open_below_next_square_step
    (h_shield : RNS.SquareRootShield.square_root_shield) : open_below_next_square := by
  rintro p q n ⟨hq, hpq, hgap⟩ hn2 hpn hnq hopen
  rw [h_shield n n hn2 le_rfl]
  rintro ⟨w, hw, hwn, _, hwle⟩
  rcases Nat.lt_or_ge p w with h | h
  · have hwq : q ≤ w := by
      by_contra hc
      exact hgap w h (by omega) hw
    have h1 : w * w ≤ n := Nat.le_sqrt.mp hwle
    have h2 : q * q ≤ w * w := Nat.mul_le_mul hwq hwq
    omega
  · exact hopen w hw h hwn

theorem twin_window_iff_step
    (h_shield : RNS.SquareRootShield.square_root_shield) : twin_window_iff := by
  classical
  have hopen := open_below_next_square_step h_shield
  constructor
  · intro htpc N
    obtain ⟨r, hr, hNr, _⟩ := Nat.exists_prime_lt_and_le_two_mul (N + 1) (by omega)
    obtain ⟨t, hrt, ht, ht2⟩ := htpc (r * r)
    have hr2 : 2 ≤ r := hr.two_le
    have hrr : 2 * r ≤ r * r := Nat.mul_le_mul_right r hr2
    set P : Nat → Prop := fun w => w.Prime ∧ w * w ≤ t + 2 with hP
    have hPr : P r := ⟨hr, by omega⟩
    have hrle : r ≤ t + 2 := by omega
    set p := Nat.findGreatest P (t + 2) with hpdef
    have hpP : P p := Nat.findGreatest_spec hrle hPr
    have hrp : r ≤ p := Nat.le_findGreatest hrle hPr
    have hp : p.Prime := hpP.1
    have hpp : p * p ≤ t + 2 := hpP.2
    have hex : ∃ s, p < s ∧ s.Prime := by
      obtain ⟨s, hs, hsp⟩ := Nat.exists_infinite_primes (p + 1)
      exact ⟨s, by omega, hsp⟩
    set q := Nat.find hex with hqdef
    have hqspec : p < q ∧ q.Prime := Nat.find_spec hex
    have hgap : ∀ s, p < s → s < q → ¬ s.Prime := by
      intro s h1 h2 hs
      have := Nat.find_min' hex ⟨h1, hs⟩
      omega
    have hqq : t + 2 < q * q := by
      by_contra hc
      have hqle : q ≤ t + 2 := by
        have : q ≤ q * q := Nat.le_mul_self q
        omega
      have hPq : P q := ⟨hqspec.2, by omega⟩
      have := Nat.le_findGreatest hqle hPq
      omega
    have hp2 : 2 ≤ p := hp.two_le
    have hpp2 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
    have hpt : p < t := by omega
    refine ⟨p, by omega, hp, q, t, ⟨hqspec.2, hqspec.1, hgap⟩, hpt, hqq, ?_, ?_⟩
    · intro w hw hwp hwd
      rcases ht.eq_one_or_self_of_dvd w hwd with h | h
      · exact hw.one_lt.ne' h
      · omega
    · intro w hw hwp hwd
      rcases ht2.eq_one_or_self_of_dvd w hwd with h | h
      · exact hw.one_lt.ne' h
      · omega
  · intro hwin N
    obtain ⟨p, hNp, hp, q, n, hnext, hpn, hnq, ho1, ho2⟩ := hwin N
    have hp2 : 2 ≤ p := hp.two_le
    refine ⟨n, by omega, ?_, ?_⟩
    · exact hopen p q n hnext (by omega) hpn (by omega) ho1
    · exact hopen p q (n + 2) hnext (by omega) (by omega) hnq ho2

end RNS.TwinSquareWindow
