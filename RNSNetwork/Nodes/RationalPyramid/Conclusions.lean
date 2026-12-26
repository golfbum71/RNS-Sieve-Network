/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Set.Defs
import RNSNetwork.Vocabulary

/-!
# RationalPyramid — rooms, pairs, the pyramid of fractions, and the trails to the reals

Sizes of infinity by filling rooms with none left over. The two columns fill
whole-numbered rooms (`two_per_room`). The real numbers from 0 up to a start
pair off two to a room by adding to that start, with 0 and the lonely half
sharing the last room (`pairs_fill`), and no room belongs to two starts
(`room_has_one_start`). In the pyramid of all fractions every spot is one
start and one multiple (`start_and_multiple`), the skipped spots of each start
never end although their set of values has one member (`endless_skips`), and
the whole pyramid fits on one path while the reals do not (`pyramid_listed`).
The rationals still reach the reals: walking left or right through the
Stern-Brocot tree, the trail of a positive irrational closes in on it
(`trail_closes_in`), and no other positive irrational makes the same left and
right turns (`trail_is_unique`).

The sizes of infinity are Cantor's and the tree is Stern's and Brocot's. The
arrangement, and closing the pairing by giving 0 and the half one room, are
Geoffrey Fischer's.

Proof: `RNSSolutions/RationalPyramid.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.RationalPyramid

/-- The one-guest-per-room list of the two columns: even rooms take the 6n-1
column and odd rooms the 6n+1 column, giving 5, 7, 11, 13, 17, 19, ... from
room 0 on. -/
def column_guest (room : Nat) : Nat :=
  if room % 2 = 0 then col_minus (room / 2) else col_plus (room / 2 + 1)

/-- In plain words: The two numbers 6n − 1 and 6n + 1 that share a room can be spread out to one per
room, with nobody left over and nobody in two rooms.

**Two per room is one per room.** Every number from 5 up in the 6n-1 or 6n+1
column is the guest of exactly one room, and every guest is such a number. -/
def two_per_room : Prop :=
  (∀ room : Nat, 5 ≤ column_guest room ∧
    (column_guest room % 6 = 5 ∨ column_guest room % 6 = 1)) ∧
  ∀ m : Nat, 5 ≤ m → (m % 6 = 5 ∨ m % 6 = 1) → ∃! room : Nat, column_guest room = m

open Classical in
/-- The room-mate of a number under a start: the number that adds with it to
the start, except that 0 and half the start share a room. -/
noncomputable def partner (start x : ℝ) : ℝ :=
  if x = 0 then start / 2 else if x = start / 2 then 0 else start - x

/-- In plain words: Pick any positive start; the real numbers from 0 up to it, leaving out the start
itself, pair off exactly two to a room with none left over, and every pair adds to the start except
the room shared by 0 and the half.

**The pairs fill the rooms.** Each number's partner is in the same range, is a
different number, and has the first number as its own partner; apart from 0 and
the half, the two add to the start. -/
def pairs_fill : Prop :=
  ∀ start : ℝ, 0 < start → ∀ x ∈ Set.Ico 0 start,
    partner start x ∈ Set.Ico 0 start ∧ partner start x ≠ x ∧
    partner start (partner start x) = x ∧
    (x ≠ 0 → x ≠ start / 2 → x + partner start x = start)

/-- In plain words: The same two numbers never share a room under two different starts, so a pair
tells you the start it came from.

**Every room has one start.** If a room under one start holds the same two
numbers as a room under another, the starts are equal. -/
def room_has_one_start : Prop :=
  ∀ start₁ start₂ : ℝ, 0 < start₁ → 0 < start₂ →
    ∀ x ∈ Set.Ico 0 start₁, ∀ y ∈ Set.Ico 0 start₂,
      ({x, partner start₁ x} : Set ℝ) = {y, partner start₂ y} → start₁ = start₂

/-- In plain words: Every spot in the pyramid of fractions comes from exactly one fraction in lowest
terms and exactly one multiple of it.

**One start, one multiple.** A top and a bottom, both positive, are a common
multiple times a top and bottom with no shared factor, in exactly one way. -/
def start_and_multiple : Prop :=
  ∀ top bottom : Nat, 0 < top → 0 < bottom →
    ∃! t : Nat × Nat × Nat, 0 < t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      top = t.2.2 * t.1 ∧ bottom = t.2.2 * t.2.1

/-- The spots of the pyramid holding a multiple of one fraction, such as 1/2,
2/4, 3/6, ... -/
def line_of_spots (top bottom : Nat) : Set (Nat × Nat) :=
  {s | ∃ k : Nat, 0 < k ∧ s = (k * top, k * bottom)}

/-- In plain words: The repeats of any fraction in the pyramid never end, yet the set of their
values has just one member.

**Endless skips, one value.** The line of spots of any fraction is infinite,
and the set of values on that line is the single value of the fraction. -/
def endless_skips : Prop :=
  ∀ top bottom : Nat, 0 < top → 0 < bottom →
    (line_of_spots top bottom).Infinite ∧
    {q : ℚ | ∃ s ∈ line_of_spots top bottom, q = (s.1 : ℚ) / (s.2 : ℚ)} =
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
def trail_is_unique : Prop :=
  ∀ x y : ℝ, 0 < x → Irrational x → 0 < y → Irrational y →
    (∀ n : Nat, turns_left x n ↔ turns_left y n) → x = y

end RNS.RationalPyramid
