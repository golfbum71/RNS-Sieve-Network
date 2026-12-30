/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Set.UnorderedInterval
import RNSNetwork.Vocabulary

/-!
# RationalPyramid — rooms, pairs, the pyramid of fractions, and the trails to the reals

Rooms with none left over, then sizes of infinity. The real numbers from one
point of the number line to another, keeping the first and leaving out the
second, split into pairs, two to a room, as mirror images across the middle,
with the kept end and the lonely middle sharing one room (`pairs_fill`).
Measured from any fixed kept end, no room belongs to two starts
(`room_has_one_start`); between any two points, a mirror pair still tells where
the middle is (`pair_has_one_middle`). In the pyramid of all fractions every spot is one
start and one multiple (`start_and_multiple`), the skips of each start (its
repeats) never end although their set of values has one member
(`endless_skips_one_value`), and, comparing sizes of infinity, the whole
pyramid fits on one path while the reals do not (`pyramid_listed`).
The rationals still reach the reals: walking left or right through the
Stern-Brocot tree, the trail of a positive irrational closes in on it
(`trail_closes_in`), and no other positive irrational makes the same left and
right turns (`turns_determine_number`).

The sizes of infinity are Cantor's and the tree is Stern's and Brocot's. The
arrangement, closing the pairing by giving the kept end and the middle one room,
and pairing at any point of the number line, are Geoffrey Fischer's.

Proof: `RNSSolutions/RationalPyramid.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.RationalPyramid

/-- The numbers from a kept end to a left-out end, in either direction: the kept
end is in, the left-out end is not. -/
def stretch (kept left_out : ℝ) : Set ℝ := Set.uIcc kept left_out \ {left_out}

open Classical in
/-- The room-mate of a number on a stretch: its mirror image across the middle,
except that the kept end and the middle share a room. -/
noncomputable def partner (kept left_out x : ℝ) : ℝ :=
  if x = kept then (kept + left_out) / 2
  else if x = (kept + left_out) / 2 then kept
  else kept + left_out - x

/-- In plain words: Pick any two different points on the number line, keep one and leave out the
other; the real numbers from one to the other pair off exactly two to a room with none left over,
and every pair adds to the two ends added together, except the room shared by the kept end and the
middle.

**The pairs fill the rooms.** Each number's partner is on the same stretch, is
a different number, and has the first number as its own partner; apart from the
kept end and the middle, the two add to the sum of the ends. -/
def pairs_fill : Prop :=
  ∀ kept left_out : ℝ, kept ≠ left_out → ∀ x ∈ stretch kept left_out,
    partner kept left_out x ∈ stretch kept left_out ∧ partner kept left_out x ≠ x ∧
    partner kept left_out (partner kept left_out x) = x ∧
    (x ≠ kept → x ≠ (kept + left_out) / 2 → x + partner kept left_out x = kept + left_out)

/-- In plain words: Keep one end fixed anywhere on the number line and measure to any start other
than that end; the same two numbers never share a room under two different starts, so a pair tells
you the start it came from.

**Every room has one start.** If a room on the stretch from a kept end to one
start holds the same two numbers as a room on the stretch from the same kept
end to another, the starts are equal. -/
def room_has_one_start : Prop :=
  ∀ kept start₁ start₂ : ℝ, start₁ ≠ kept → start₂ ≠ kept →
    ∀ x ∈ stretch kept start₁, ∀ y ∈ stretch kept start₂,
      ({x, partner kept start₁ x} : Set ℝ) = {y, partner kept start₂ y} → start₁ = start₂

/-- In plain words: Take any two points on the number line and two numbers that are mirror images
across their middle, not counting the room shared by the kept end and the middle; if the same two
numbers are also such a mirror pair for another two points, both have the same middle.

**Every mirror pair has one middle.** The kept end and the middle, whose room
is not a mirror pair, are set aside on both stretches. -/
def pair_has_one_middle : Prop :=
  ∀ kept₁ left_out₁ kept₂ left_out₂ x y : ℝ,
    x ≠ kept₁ → x ≠ (kept₁ + left_out₁) / 2 → y ≠ kept₂ → y ≠ (kept₂ + left_out₂) / 2 →
      ({x, partner kept₁ left_out₁ x} : Set ℝ) = {y, partner kept₂ left_out₂ y} →
        (kept₁ + left_out₁) / 2 = (kept₂ + left_out₂) / 2

/-- In plain words: Every spot in the pyramid of fractions comes from exactly one fraction in lowest
terms and exactly one multiple of it.

**One start, one multiple.** A positive top and any bottom are a common
multiple times a top and bottom with no shared factor, in exactly one way. -/
def start_and_multiple : Prop :=
  ∀ top bottom : Nat, 0 < top →
    ∃! t : Nat × Nat × Nat, 0 < t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      top = t.2.2 * t.1 ∧ bottom = t.2.2 * t.2.1

/-- The skips of a fraction: the spots of the pyramid holding it or one of its
repeats, such as 1/2, 2/4, 3/6, ... -/
def skips (top bottom : Nat) : Set (Nat × Nat) :=
  {s | ∃ k : Nat, 0 < k ∧ s = (k * top, k * bottom)}

/-- In plain words: The repeats of any fraction in the pyramid never end, yet the set of their
values has just one member.

**Endless skips, one value.** The skips of a fraction with a positive top are
infinite, and the set of their values is the single value of the fraction. -/
def endless_skips_one_value : Prop :=
  ∀ top bottom : Nat, 0 < top →
    (skips top bottom).Infinite ∧
    {q : ℚ | ∃ s ∈ skips top bottom, q = (s.1 : ℚ) / (s.2 : ℚ)} =
      {(top : ℚ) / (bottom : ℚ)}

/-- In plain words: One path visits every spot of the pyramid, but every list of real numbers, one
per whole-numbered room, leaves out some real number between 0 and 1.

**The pyramid is listed, the reals are not.** -/
def pyramid_listed : Prop :=
  (∃ path : Nat → Nat × Nat, ∀ top bottom : Nat, ∃ step : Nat, path step = (top, bottom)) ∧
  ∀ rooms : Nat → ℝ, ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∀ n : Nat, rooms n ≠ x

/-- The nearest fractions on each side while walking the Stern-Brocot tree,
each kept as a top and a bottom. -/
structure Neighbors where
  /-- Top of the neighbor on the left. -/
  left_top : Nat
  /-- Bottom of the neighbor on the left. -/
  left_bottom : Nat
  /-- Top of the neighbor on the right. -/
  right_top : Nat
  /-- Bottom of the neighbor on the right. -/
  right_bottom : Nat

/-- Top of the fraction being stood on: the two neighbors' tops added. -/
def Neighbors.standing_top (s : Neighbors) : Nat := s.left_top + s.right_top

/-- Bottom of the fraction being stood on: the two neighbors' bottoms added. -/
def Neighbors.standing_bottom (s : Neighbors) : Nat := s.left_bottom + s.right_bottom

open Classical in
/-- One step down the tree. Going left, the fraction being stood on becomes the
right neighbor; going right, it becomes the left neighbor. -/
noncomputable def Neighbors.take_turn (s : Neighbors) (go_left : Prop) : Neighbors :=
  if go_left then ⟨s.left_top, s.left_bottom, s.standing_top, s.standing_bottom⟩
  else ⟨s.standing_top, s.standing_bottom, s.right_top, s.right_bottom⟩

/-- The walk toward a real number: start between 0/1 and 1/0, standing on 1/1,
and at each step go left when the number is smaller than the fraction being
stood on. (The comparison is multiplied out by the bottom.) -/
noncomputable def walk (x : ℝ) : Nat → Neighbors
  | 0 => ⟨0, 1, 1, 0⟩
  | n + 1 => (walk x n).take_turn
      (x * ((walk x n).standing_bottom : ℝ) < ((walk x n).standing_top : ℝ))

/-- The number turns left at a step of its walk. -/
def turns_left (x : ℝ) (n : Nat) : Prop :=
  x * ((walk x n).standing_bottom : ℝ) < ((walk x n).standing_top : ℝ)

/-- The fraction the walk stands on after a number of steps. -/
noncomputable def trail (x : ℝ) (n : Nat) : ℚ :=
  ((walk x n).standing_top : ℚ) / ((walk x n).standing_bottom : ℚ)

/-- In plain words: For any positive irrational number, the fractions on its trail get as close to
it as you like and stay that close.

**The trail closes in.** -/
def trail_closes_in : Prop :=
  ∀ x : ℝ, 0 < x → Irrational x →
    ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → |x - (trail x n : ℝ)| < ε

/-- In plain words: Two positive irrational numbers whose trails make the same left and right turns
forever are the same number.

**The turns belong to one number.** -/
def turns_determine_number : Prop :=
  ∀ x y : ℝ, 0 < x → Irrational x → 0 < y → Irrational y →
    (∀ n : Nat, turns_left x n ↔ turns_left y n) → x = y

end RNS.RationalPyramid
