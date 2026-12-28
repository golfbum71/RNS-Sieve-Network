/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.PileUpLock.Conclusions

/-!
# ModulusLift — a check passed at one cycle carries up to every multiple of it

The residue sieve of the record proofs works modulus by modulus. A list of
speeds is good at a denominator when some time with that denominator is lonely.
A good time with one denominator is also a good time with any multiple of it
(stretch the numerator by the same factor), and whether a list is good depends
only on the speeds' remainders. So a list whose remainders were already good at
a smaller cycle never needs checking at a larger cycle built on it
(`good_at_map_emod_of_dvd`, the lonely-time half of Trakulthongchai's Lemma 7); and a
number sharing a factor with the smaller cycle shares one with every multiple of
it (`gcd_ne_one_of_dvd`), the fact behind the lemma's other half. Here "lonely" means
at least one n-th of a lap from the start, with n chosen freely (the number of
speeds plus 1 in the application). This is the
same climb as rotating one more wheel into the combined cycle.

Trakulthongchai 2026, Definition 6 and Lemma 7 (arXiv 2511.22427), the sieve
that took the record to nine and ten runners. Uses only the vocabulary of
`PileUpLock`.

Proof: `RNSSolutions/ModulusLift.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.ModulusLift

open RNS.PileUpLock

/-- A list (multiset) of speeds is **good at the denominator `d`** for a field
of `n` runners when some time with denominator `d` puts every speed at least
`1 / n` of a lap from the start. -/
def good_at (n d : ℕ) (R : Multiset ℤ) : Prop :=
  ∃ t : ℤ, ∀ r ∈ R, far n d (r * t)

/-- In plain words: Cutting a lap into more parts (c times as many) and moving c times as far lands
you in the same place, so being far from the start is unchanged.

**Stretching the cycle.** The point `c * y` of a lap of `c * d` parts is the
same place as the point `y` of a lap of `d` parts. -/
def far_scale : Prop :=
  ∀ (n d c : ℕ) (y : ℤ), 0 < c → (far n (c * d) ((c : ℤ) * y) ↔ far n d y)

/-- In plain words: If a list of speeds has a lonely time when the lap is cut into some number of
parts, it still has one when the lap is cut into any multiple of that number.

**Good at a cycle, good at every multiple.** -/
def good_lifts : Prop :=
  ∀ (n d d' : ℕ) (R : Multiset ℤ), 0 < d' → d ∣ d' → good_at n d R → good_at n d' R

/-- In plain words: Whether a list of speeds has a lonely time for a given number of parts depends
only on each speed's remainder for that number.

**Only remainders matter for being good.** -/
def good_residues : Prop :=
  ∀ (n d : ℕ) (R : Multiset ℤ), good_at n d (R.map (fun r => r % (d : ℤ))) ↔ good_at n d R

/-- In plain words: If the speeds' remainders for one cycle have a lonely time, then their remainders
for any multiple of that cycle have one too (the lonely-time half of Trakulthongchai's Lemma 7;
lonely here means at least one n-th of a lap from the start, with n chosen freely).

**Good remainders at a cycle stay good at its multiples.** If the
remainders of a list for the cycle `d` are good, so are its remainders for any
multiple `d'` of `d`. Read backwards: a list that is bad at the larger cycle was already bad at
the smaller. -/
def good_at_map_emod_of_dvd : Prop :=
  ∀ (n d d' : ℕ) (R : Multiset ℤ), 0 < d' → d ∣ d' →
    good_at n d (R.map (fun r => r % (d : ℤ))) → good_at n d' (R.map (fun r => r % (d' : ℤ)))

/-- In plain words: If a number shares a factor with a cycle length, it shares a factor with every
multiple of that length.

**A shared factor with the cycle carries up.** If a number shares a factor
with the cycle `d`, it shares one with every multiple of `d`. -/
def gcd_ne_one_of_dvd : Prop :=
  ∀ (A : ℤ) (d d' : ℕ), d ∣ d' → Int.gcd A d ≠ 1 → Int.gcd A d' ≠ 1

end RNS.ModulusLift
