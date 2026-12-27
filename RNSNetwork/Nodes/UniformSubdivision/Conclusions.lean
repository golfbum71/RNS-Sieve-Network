/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# UniformSubdivision — equal shares of survivors in equal intervals

Choose one wheel to rotate and freeze the others. The full cycle of all the
wheels splits into as many equal intervals as the rotating wheel's size minus
one, and every interval holds the same number of survivors: one full cycle's
worth of the frozen wheels' survivors.

Split by column, the result depends on which side the rotating wheel sits on.
A wheel on the 6n+1 side gives each column exactly its share in every
interval. A wheel on the 6n-1 side swaps columns when it removes its
multiples, so the count up to the end of each interval is off by the
difference between the two columns' survivor counts in the overhang.

Proof: `RNSSolutions/UniformSubdivision.lean`, which rests on no other
node. All seven claims are proved. Metadata: `formalization.yaml`.

Prior work: the whole-count form is a case of D. H. Lehmer, "The
distribution of totatives", Canad. J. Math. 7 (1955), Theorem 4: a prime
factor leaving remainder 1 on division by the number of intervals forces an
even split. Here the number of intervals is the rotating prime minus one.
G. F. Grob and M. Schmitt, arXiv:1905.03117 (2019), Theorems 6-9, restate
it. The 6n+1-side column form runs on the same mechanism; the 6n-1-side
correction term was not found in the literature searched so far.
-/

namespace RNS.UniformSubdivision

/-- In plain words: The survivors of a set of wheels repeat with the cycle: up to some number of
full cycles plus a remainder, there are that many cycles' worth of survivors plus the survivors
up to the remainder.

**Frozen wheels repeat.** Survivors of a set of wheels repeat with period
equal to the product of the wheel sizes: up to some number of full cycles
plus a remainder, the count is that many full cycles' worth plus the count up
to the remainder. -/
def frozen_wheels_repeat : Prop :=
  ∀ (W : Finset Nat) (m r : Nat),
    (survivors_upto W (m * W.prod id + r)).card
      = m * (survivors_upto W (W.prod id)).card + (survivors_upto W r).card

/-- In plain words: Adding a new prime wheel removes exactly its multiples among the old survivors,
and those match one-for-one the old survivors up to the bound divided by the new prime
(Meissel's identity).

**One wheel removed.** Adding a new prime wheel to a set of prime wheels
removes exactly its multiples, and those correspond one-for-one with the old
survivors up to the bound divided by the new prime (Meissel's identity). -/
def one_wheel_removed : Prop :=
  ∀ (W : Finset Nat) (p N : Nat), p.Prime → (∀ q ∈ W, q.Prime) → p ∉ W →
    (survivors_upto (insert p W) N).card
      = (survivors_upto W N).card - (survivors_upto W (N / p)).card

/-- In plain words: With one new wheel added, the full cycle splits into (new wheel − 1) equal
pieces, and each piece holds exactly one old cycle's worth of survivors.

**Uniform subdivision.** With frozen wheels `W` and rotating wheel `p`,
the survivors of all the wheels up to the end of the `K`-th interval (the full
cycle split into `p - 1` equal parts, rounded down) number exactly `K` full
cycles' worth of the frozen wheels' survivors. -/
def uniform_subdivision : Prop :=
  ∀ (W : Finset Nat) (p K : Nat), p.Prime → (∀ q ∈ W, q.Prime) → p ∉ W →
    (survivors_upto (insert p W) (K * (W.prod id * p) / (p - 1))).card
      = K * (survivors_upto W (W.prod id)).card

/-- In plain words: With 2 and 3 among the wheels and the new wheel one above a multiple of 6, each
column gets exactly its fair share in every one of those pieces.

**Uniform subdivision, rotating wheel on the 6n+1 side.** When the frozen
wheels include 2 and 3 and the rotating wheel leaves remainder 1 on division
by 6, each column gets exactly its share: `K` full frozen cycles' worth of
that column's survivors. -/
def uniform_subdivision_plus_side : Prop :=
  ∀ (W : Finset Nat) (p K r : Nat), p.Prime → (∀ q ∈ W, q.Prime) → p ∉ W →
    2 ∈ W → 3 ∈ W → p % 6 = 1 →
    (column_survivors_upto (insert p W) r (K * (W.prod id * p) / (p - 1))).card
      = K * (column_survivors_upto W r (W.prod id)).card

/-- In plain words: With 2 and 3 among the wheels and the new wheel one below a multiple of 6, each
column's count from the start up to the end of the K-th piece differs from K fair shares by the
difference between the two columns' old survivors in the overhang (K old cycles divided by the new
wheel minus one).

**Uniform subdivision, rotating wheel on the 6n-1 side.** When the frozen
wheels include 2 and 3 and the rotating wheel leaves remainder 5 on division
by 6, its multiples swap columns. Each column's count then differs from its
share by the difference between the two columns' frozen survivors in the
overhang (up to `K` full frozen cycles divided by `p - 1`). Written with
both sides added, to avoid truncated subtraction. -/
def uniform_subdivision_minus_side : Prop :=
  ∀ (W : Finset Nat) (p K r : Nat), p.Prime → (∀ q ∈ W, q.Prime) → p ∉ W →
    2 ∈ W → 3 ∈ W → p % 6 = 5 →
    (column_survivors_upto (insert p W) r (K * (W.prod id * p) / (p - 1))).card
        + (column_survivors_upto W (6 - r) (K * W.prod id / (p - 1))).card
      = K * (column_survivors_upto W r (W.prod id)).card
        + (column_survivors_upto W r (K * W.prod id / (p - 1))).card

/-- In plain words: With 2 and 3 among the wheels, the survivors in each column repeat with the
cycle.

**Frozen wheels repeat, within one column.** With wheels 2 and 3 frozen,
survivors in each column repeat with the cycle, exactly as the whole count
does. -/
def column_frozen_repeat : Prop :=
  ∀ (W : Finset Nat) (r K N : Nat), 2 ∈ W → 3 ∈ W →
    (column_survivors_upto W r (K * W.prod id + N)).card
      = K * (column_survivors_upto W r (W.prod id)).card
        + (column_survivors_upto W r N).card

/-- In plain words: Meissel's identity within one column: the new prime's multiples in a column
match the old survivors in the column that multiplying by the prime carries there.

**One wheel removed, within one column.** If multiplying by the new prime
carries column `r'` to column `r`, then the survivors in column `r` after
adding the new wheel, plus the old survivors in column `r'` up to the bound
divided by the new prime, make up the old survivors in column `r`. -/
def column_one_wheel_removed : Prop :=
  ∀ (W : Finset Nat) (p N r r' : Nat), p.Prime → (∀ q ∈ W, q.Prime) → p ∉ W →
    (∀ j, p * j % 6 = r ↔ j % 6 = r') →
    (column_survivors_upto (insert p W) r N).card + (column_survivors_upto W r' (N / p)).card
      = (column_survivors_upto W r N).card

end RNS.UniformSubdivision
