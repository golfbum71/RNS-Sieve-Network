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
and `q`, the least prime above `p` (`window_of_le`); Bertrand's postulate puts
a prime above the bound below `√(t + 2)`, so `p` is beyond the bound too.
-/

namespace RNS.TwinSquareWindow

/-- The claim `open_below_next_square`, from `SquareRootShield.square_root_shield`. -/
theorem open_below_next_square_step
    (h_shield : RNS.SquareRootShield.square_root_shield) : open_below_next_square := by
  -- Take consecutive primes p and q, and a number n between p and q² that no prime up to p
  -- divides.
  rintro p q n ⟨-, -, -, hgap⟩ hn2 hpn hnq hopen
  -- By the square-root shield, n is prime unless some prime w at most √n properly divides it.
  rw [h_shield n n hn2 le_rfl]
  -- Suppose such a w existed.
  rintro ⟨w, hw, hwn, _, hwle⟩
  -- Either w is bigger than p, or at most p.
  rcases Nat.lt_or_ge p w with h | h
  -- If w is bigger than p, it is at least q (no primes lie strictly between p and q);
  · have hwq : q ≤ w := by
      by_contra hc
      exact hgap w hw h (by omega)
    -- but w × w is at most n,
    have h1 : w * w ≤ n := Nat.le_sqrt.mp hwle
    -- and q × q is at most w × w,
    have h2 : q * q ≤ w * w := Nat.mul_le_mul hwq hwq
    -- so q² ≤ n, contradicting n < q².
    omega
  -- If w is at most p, it cannot divide n, by assumption.
  · exact hopen ⟨w, hw, h, hwn⟩

/-- **Key.** Above the square of a prime `r`, every number `m` has a window: consecutive primes
`p`, `q` with `r ≤ p`, `p² ≤ m < q²` (`p` the largest prime whose square is at most `m`). -/
private theorem window_of_le {r m : Nat} (hr : r.Prime) (hrm : r * r ≤ m) :
    ∃ p q : Nat, consecutive_primes p q ∧ r ≤ p ∧ p * p ≤ m ∧ m < q * q := by
  classical
  -- Look at the primes whose square is at most m.
  set P : Nat → Prop := fun w => w.Prime ∧ w * w ≤ m with hP
  -- r is one of them.
  have hPr : P r := ⟨hr, hrm⟩
  have hrle : r ≤ m := le_trans (Nat.le_mul_self r) hrm
  -- Let p be the largest such prime.
  set p := Nat.findGreatest P m with hpdef
  -- p is such a prime, at least r.
  have hpP : P p := Nat.findGreatest_spec hrle hPr
  have hrp : r ≤ p := Nat.le_findGreatest hrle hPr
  -- There is a prime after p;
  have hex : ∃ s, p < s ∧ s.Prime := by
    obtain ⟨s, hs, hsp⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨s, by omega, hsp⟩
  -- let q be the first one.
  set q := Nat.find hex with hqdef
  have hqspec : p < q ∧ q.Prime := Nat.find_spec hex
  -- No prime lies strictly between p and q.
  have hgap : ∀ s, s.Prime → p < s → s < q → False := by
    intro s hs h1 h2
    have := Nat.find_min' hex ⟨h1, hs⟩
    omega
  -- q² is beyond m, since p was the largest prime with square at most m.
  have hqq : m < q * q := by
    by_contra hc
    have hqle : q ≤ m := le_trans (Nat.le_mul_self q) (by omega)
    have hPq : P q := ⟨hqspec.2, by omega⟩
    have := Nat.le_findGreatest hqle hPq
    omega
  exact ⟨p, q, ⟨hpP.1, hqspec.2, hqspec.1, hgap⟩, hrp, hpP.2, hqq⟩

/-- The claim `twin_window_iff`, from `SquareRootShield.square_root_shield`. -/
theorem twin_window_iff_step
    (h_shield : RNS.SquareRootShield.square_root_shield) : twin_window_iff := by
  -- Keep the lemma above at hand.
  have hopen := open_below_next_square_step h_shield
  -- Two directions.
  constructor
  -- First direction: infinitely many twin primes give a twin pair in a window past any bound N.
  · intro htpc N
    -- Take a prime r above N (Bertrand's postulate gives one up to 2N + 2).
    obtain ⟨r, hr, hNr, _⟩ := Nat.exists_prime_lt_and_le_two_mul (N + 1) (by omega)
    -- Take a twin pair t, t + 2 beyond r².
    obtain ⟨t, hrt, ht, ht2⟩ := htpc (r * r)
    -- r is at least 2, so r² is at least 2r.
    have hr2 : 2 ≤ r := hr.two_le
    have hrr : 2 * r ≤ r * r := Nat.mul_le_mul_right r hr2
    -- The window of t + 2: consecutive primes p, q with r ≤ p and p² ≤ t + 2 < q².
    obtain ⟨p, q, hcons, hrp, hpp, hqq⟩ := window_of_le hr (show r * r ≤ t + 2 by omega)
    -- p is at least 2, so p² is at least 2p, and so p is below t.
    have hp2 : 2 ≤ p := hcons.1.two_le
    have hpp2 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
    have hpt : p < t := by omega
    -- So p, q and the pair t, t + 2 fit the window; check no prime up to p divides either member.
    refine ⟨p, by omega, q, t, hcons, hpt, hqq, ?_, ?_⟩
    -- t is prime, so its only prime divisor is t itself, which is bigger than p.
    · rintro ⟨w, hw, hwp, hwd⟩
      rcases ht.eq_one_or_self_of_dvd w hwd with h | h
      · exact hw.one_lt.ne' h
      · omega
    -- Likewise for t + 2.
    · rintro ⟨w, hw, hwp, hwd⟩
      rcases ht2.eq_one_or_self_of_dvd w hwd with h | h
      · exact hw.one_lt.ne' h
      · omega
  -- Second direction: a twin pair in a window past every N gives twin primes past every N.
  · intro hwin N
    -- Take the window for N.
    obtain ⟨p, hNp, q, n, hnext, hpn, hnq, ho1, ho2⟩ := hwin N
    have hp2 : 2 ≤ p := hnext.1.two_le
    -- The pair's members avoid the primes up to p and lie below q², so both are prime (lemma
    -- above).
    refine ⟨n, by omega, ?_, ?_⟩
    · exact hopen p q n hnext (by omega) hpn (by omega) ho1
    · exact hopen p q (n + 2) hnext (by omega) (by omega) hnq ho2

end RNS.TwinSquareWindow
