/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Algebra.Ring.Parity   -- `Even`, `Odd`

/-!
# GoldbachStacks — Goldbach's conjecture as a building problem

Each odd prime is drawn as a stack two wide with one point sticking up: the
prime 3 is a stack of height 1, 5 of height 2, 7 of height 3, 11 of height 5,
so a stack of height `h` stands for the prime `2h + 1`. Two stacks put
together, with their two sticking-up points making one more unit, give the
number twice their total height plus 2. Building every pair of stacks, a
target height is reached when some pair of stacks adds up to it.

This node proves that three ways of saying Goldbach's conjecture are the same:

* the usual one (every even number above 2 is a sum of two primes);
* the stack one (every target height from 2 on is built from two stacks);
* the frontier one (when stacks arrive in order, by the time a new stack
  arrives every target up to its height is already built from the stacks
  before it).

It proves the equivalences only; Goldbach's conjecture itself stays open.
Original to this project.

Proof: `RNSSolutions/GoldbachStacks.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.GoldbachStacks

/-- A stack height: a number `h` from 1 on with `2h + 1` prime (the stack of
the odd prime `2h + 1`). -/
def is_stack (h : ℕ) : Prop := 1 ≤ h ∧ (2 * h + 1).Prime

/-- The target height `T` is built from two stacks: two stack heights add up
to `T`. -/
def built (T : ℕ) : Prop := ∃ a b, is_stack a ∧ is_stack b ∧ a + b = T

/-- Goldbach's conjecture, the usual form: every even number above 2 is a
sum of two primes. -/
def goldbach : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q, p.Prime ∧ q.Prime ∧ p + q = n

/-- Goldbach's conjecture with odd primes: every even number from 6 on is a
sum of two odd primes. -/
def odd_goldbach : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ∃ p q, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p + q = n

/-- The stacks never leave a gap: every target height from 2 on is built
from two stacks. -/
def no_gap : Prop := ∀ T : ℕ, 2 ≤ T → built T

/-- The frontier stays ahead: for any two stacks in a row (no stack between
them), every target from 2 up to the height of the later one is built from
stacks no taller than the earlier one. -/
def frontier_ahead : Prop :=
  ∀ h h' : ℕ, is_stack h → is_stack h' → h < h' →
    (∀ m, h < m → m < h' → ¬ is_stack m) →
    ∀ T, 2 ≤ T → T ≤ h' →
      ∃ a b, is_stack a ∧ is_stack b ∧ a ≤ h ∧ b ≤ h ∧ a + b = T

/-- In plain words: Every even number above 2 is a sum of two primes exactly when every even number
from 6 on is a sum of two odd primes.

**Odd primes are enough.** The usual Goldbach conjecture holds exactly
when every even number from 6 on is a sum of two odd primes. -/
def goldbach_iff_odd_goldbach : Prop := goldbach ↔ odd_goldbach

/-- In plain words: Every target height from 2 on can be built from two prime stacks (a stack of
height h stands for the odd prime 2h + 1) exactly when every even number from 6 on is a sum of
two odd primes.

**Stacks never leave a gap exactly under Goldbach.** Every target from 2
on is built from two stacks exactly when every even number from 6 on is a sum
of two odd primes. -/
def no_gap_iff_odd_goldbach : Prop := no_gap ↔ odd_goldbach

/-- In plain words: The building frontier always stays ahead of each new stack exactly when the
stacks never leave a target unbuilt.

**The frontier form.** The frontier staying ahead of every new stack is
the same as the stacks never leaving a gap. -/
def frontier_ahead_iff_no_gap : Prop := frontier_ahead ↔ no_gap

/-- In plain words: The building frontier always stays ahead of each new stack exactly when
Goldbach's conjecture holds.

**The frontier form is Goldbach's conjecture.** The frontier staying
ahead of every new stack holds exactly when every even number above 2 is a
sum of two primes. -/
def frontier_ahead_iff_goldbach : Prop := frontier_ahead ↔ goldbach

end RNS.GoldbachStacks

/-! ## The wheels never force a gap (added 2026-11-23)

A stack survives the wheel of size `q` when `q` does not divide its prime
`2h + 1`. At the wheel of size 3 the stacks above height 1 have heights that
leave remainder 0 or 2, never 1. At any single wheel, the surviving heights,
taken in pairs, reach every remainder: no wheel on its own can leave a target
unbuilt. -/

namespace RNS.GoldbachStacks

/-- In plain words: Every prime stack taller than 1 has a height leaving remainder 0 or 2 on
division by 3, never 1 (otherwise 2h + 1 would be a multiple of 3).

**The wheel of size 3.** Every stack taller than 1 has a height leaving
remainder 0 or 2 on division by 3, never 1 (remainder 1 would make its prime a
multiple of 3). -/
def stack_mod_three : Prop :=
  ∀ h : ℕ, is_stack h → 2 ≤ h → h % 3 ≠ 1

/-- In plain words: On any single prime wheel, the heights whose stacks survive the wheel, taken in
pairs, reach every position, so no single wheel can leave a target unbuilt.

**No single wheel forces a gap.** For every prime `q` and every remainder
`r` modulo `q`, there are two heights `a` and `b` modulo `q` whose stacks
survive the wheel of size `q` (twice the height plus 1 is not a multiple of
`q`) and whose sum leaves remainder `r`. -/
def wheel_no_gap : Prop :=
  ∀ q : ℕ, q.Prime → ∀ r : ZMod q,
    ∃ a b : ZMod q, 2 * a + 1 ≠ 0 ∧ 2 * b + 1 ≠ 0 ∧ a + b = r

end RNS.GoldbachStacks

/-! ## All the wheels of a cycle at once (added 2026-11-23)

The combined cycle of the wheels below a bound (its length is the
primorial) reads each position as one position on every wheel. Choosing a
good pair of heights on each wheel separately and joining the choices through
the Chinese Remainder Theorem gives one pair for the whole cycle. -/

namespace RNS.GoldbachStacks

/-- In plain words: For the combined cycle of all the wheels below any bound you pick, every target
position is the sum of two positions whose stacks survive every one of those wheels, so no
finite set of wheels can leave a gap.

**No combined cycle forces a gap.** For every bound and every target
position `r` of the combined cycle of the wheels below that bound, there are
two positions `a` and `b` of the cycle whose stacks survive every one of those
wheels (on each wheel, twice the height plus 1 is not on the blocked
position) and whose sum is `r`. -/
def wheels_no_gap : Prop :=
  ∀ limit : ℕ, ∀ r : ZMod (primorial_modulus limit),
    ∃ a b : ZMod (primorial_modulus limit),
      (∀ q : active_primes limit,
        2 * crt_map limit a q + 1 ≠ 0 ∧ 2 * crt_map limit b q + 1 ≠ 0) ∧
      a + b = r

end RNS.GoldbachStacks

/-! ## The open part, stated exactly (added 2026-11-23)

A stack is an actual prime exactly when it survives every wheel up to the
square root of its prime. So a target `T` is built when some pair of heights
adding to `T` survives every wheel whose square is at most `2T + 1`. The
heights range only from 1 to `T − 1`, while the combined cycle of those wheels
(their primorial) is far longer, so the combined-cycle result above does not
reach it: this window is the open part. -/

namespace RNS.GoldbachStacks

/-- **The window statement (open, never claimed; it is Goldbach's
conjecture).** Every target `T` from 2 on is the sum of two heights `a` and
`b`, each at least 1, whose stacks survive every wheel no larger than the
square root of `2T + 1`: a wheel of size `p` with `p · p ≤ 2T + 1` divides
twice the height plus 1 only when it is that prime itself. -/
def window_no_gap : Prop :=
  ∀ T : ℕ, 2 ≤ T → ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = T ∧
    ∀ p : ℕ, p.Prime → p * p ≤ 2 * T + 1 →
      (p ∣ 2 * a + 1 → p = 2 * a + 1) ∧ (p ∣ 2 * b + 1 → p = 2 * b + 1)

/-- In plain words: The window statement (every target is two heights whose stacks survive every
wheel up to the square root of twice the target plus 1) holds exactly when the stacks never
leave a gap; the window statement itself is open and not claimed.

**The window is exactly the stack picture.** The window statement holds
exactly when the stacks never leave a gap. -/
def window_no_gap_iff_no_gap : Prop := window_no_gap ↔ no_gap

/-- In plain words: The window statement holds exactly when Goldbach's conjecture holds; the window
statement itself is open and not claimed.

**The window is exactly Goldbach's conjecture.** The window statement
holds exactly when every even number above 2 is a sum of two primes. -/
def window_no_gap_iff_goldbach : Prop := window_no_gap ↔ goldbach

end RNS.GoldbachStacks

/-! ## Layers: the stacks so far, slid over by each new stack (added 2026-12-04)

Geo's layer picture. The stacks arrive in order of height. When the stack of
height `h` arrives, it is put together with every stack no taller than itself
(itself included); the targets it builds this way form its layer. A layer is
the list of all earlier stack heights slid over by `h`, so each new stack
brings a shifted copy of the whole stack pattern so far. A layer runs from one
above the new height to twice it, and every target has a stack whose layer can
reach it. For two stacks in a row, the later layer is exactly the earlier one
slid over by the difference in height, plus one new mark at twice the new
height. The layers covering every target is Goldbach's conjecture; that cover
(`layers_cover`) is stated exactly and never claimed. -/

namespace RNS.GoldbachStacks

/-- The layer of the stack of height `h`: the target `T` is in it when `T` is
`h` plus the height of a stack no taller than `h`. -/
def layer (h T : ℕ) : Prop := ∃ b, is_stack b ∧ b ≤ h ∧ h + b = T

/-- In plain words: The layer of a stack of height h (h plus each stack no taller than it) runs from
h + 1 up to 2h.

**The span of a layer.** Every target in the layer of height `h` lies from
one above `h` up to twice `h`. -/
def layer_span : Prop := ∀ h T : ℕ, layer h T → h + 1 ≤ T ∧ T ≤ 2 * h

/-- In plain words: Every target from 2 on lies in the span of some stack's layer: there is a stack
between half the target and one less than it (Bertrand's postulate).

**Every target has a stack in its window.** For every target `T` from 2 on
there is a stack whose layer spans `T`: its height is at most one less than
`T` and at least half of `T`. -/
def window_has_stack : Prop :=
  ∀ T : ℕ, 2 ≤ T → ∃ h, is_stack h ∧ h + 1 ≤ T ∧ T ≤ 2 * h

/-- In plain words: A layer slid over by the difference in heights lies inside every later layer.

**The shift law.** A layer slid over by the difference in height lies
inside every later layer: if `T` is in the layer of `h` and `h'` is at least
`h`, then `T` plus the difference is in the layer of `h'`. -/
def layer_shift : Prop :=
  ∀ h h' T : ℕ, h ≤ h' → layer h T → layer h' (T + (h' - h))

/-- In plain words: For two stacks in a row, every target of the later layer is either the new top
mark (twice the later height) or a target of the earlier layer slid over by the difference in
heights.

**The next layer.** For two stacks in a row (no stack between them), every
target in the later layer is either the new mark, twice the later height, or a
target of the earlier layer slid over by the difference in height. With the
shift law, the later layer is exactly the earlier one slid over plus the new
mark. -/
def layer_next : Prop :=
  ∀ h h' : ℕ, is_stack h → is_stack h' → h < h' →
    (∀ m, h < m → m < h' → ¬ is_stack m) →
    ∀ T, layer h' T → T = 2 * h' ∨ (h' - h ≤ T ∧ layer h (T - (h' - h)))

/-- **The layers cover every target (open, never claimed; it is Goldbach's
conjecture).** Every target from 2 on is in the layer of some stack. -/
def layers_cover : Prop := ∀ T : ℕ, 2 ≤ T → ∃ h, is_stack h ∧ layer h T

/-- In plain words: The layers together cover every target from 2 on exactly when the stacks never
leave a gap.

**The cover is the stack picture.** The layers cover every target exactly
when the stacks never leave a gap. -/
def layers_cover_iff_no_gap : Prop := layers_cover ↔ no_gap

/-- In plain words: The layers cover every target from 2 on exactly when Goldbach's conjecture
holds; the cover itself is open and not claimed.

**The cover is Goldbach's conjecture.** The layers cover every target
exactly when every even number above 2 is a sum of two primes. -/
def layers_cover_iff_goldbach : Prop := layers_cover ↔ goldbach

end RNS.GoldbachStacks

/-! ## Rails, reach and combs (added 2026-12-06)

Three facts from the layer notes (docs/GOLDBACH_NOTES.md) that follow exactly
from the 6n±1 scaffold. The rail rule: which 6n±1 rails can pair to reach a
stack count is decided by the stack count's remainder on division by 3; with it
comes the distance rule, which says when the two primes' distance from the
middle is a multiple of 3. The reach rule: the distance from a stack count up
to the layer that fills it is the prime gaps added up over the shifts in
between. The comb rule: for an even number, a wheel's comb counted from 0 and
its comb counted back from the even number are the same comb exactly when the
wheel divides the even number, and share no tooth otherwise. -/

namespace RNS.GoldbachStacks

/-- In plain words: Two primes from 5 on that add to twice a stack count N are both on the 6n + 1
rail when N leaves remainder 1 on division by 3, both on the 6n − 1 rail when it leaves 2, and
on different rails when it leaves 0.

**The rail rule.** Two primes from 5 on that add to twice a stack count:
when the stack count leaves remainder 1 on division by 3 both are on the 6n+1
rail; remainder 2, both on the 6n−1 rail (remainder 5 on division by 6);
remainder 0, one on each rail. -/
def rail_rule : Prop :=
  ∀ p q N : ℕ, p.Prime → q.Prime → 5 ≤ p → 5 ≤ q → p + q = 2 * N →
    (N % 3 = 1 → p % 6 = 1 ∧ q % 6 = 1) ∧
    (N % 3 = 2 → p % 6 = 5 ∧ q % 6 = 5) ∧
    (N % 3 = 0 → (p % 6 = 1 ∧ q % 6 = 5) ∨ (p % 6 = 5 ∧ q % 6 = 1))

/-- In plain words: When N − k and N + k are both primes from 5 on, the distance k is a multiple of
3 exactly when N is not.

**The distance rule.** If a stack count minus a distance and the stack
count plus that distance are both primes from 5 on, the distance is a multiple
of 3 when the stack count is not, and is not a multiple of 3 when the stack
count is. -/
def distance_rule : Prop :=
  ∀ N k : ℕ, k ≤ N → 5 ≤ N - k → (N - k).Prime → (N + k).Prime →
    (N % 3 ≠ 0 → k % 3 = 0) ∧ (N % 3 = 0 → k % 3 ≠ 0)

/-- The gaps along a list of numbers that starts from `a`: the first gap is from
`a` to the first entry, then from each entry to the next. -/
def gapsFrom : ℕ → List ℕ → ℕ
  | _, [] => 0
  | a, b :: t => (b - a) + gapsFrom b t

/-- The last number reached: `a` itself when the list is empty. -/
def lastFrom : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, b :: t => lastFrom b t

/-- The list rises from `a`: each entry is at least the one before it. -/
def risingFrom : ℕ → List ℕ → Prop
  | _, [] => True
  | a, b :: t => a ≤ b ∧ risingFrom b t

/-- In plain words: Rising from a number through a list, the start plus the gaps along the way is the
last number reached (a general fact about lists; the notes apply it to read the reach of a fill as
the prime gaps added up).

**The reach rule.** Starting from a number and rising through a list, the
start plus the gaps along the way is the last number reached. The claim is
this general list fact; the notes apply it to a stack count and the primes
that arrive until a layer lands on it (the shifts), reading the reach (the
filling prime minus the stack count) as the prime gaps added up over the
shifts. That application is not formalized. -/
def reach_is_gap_sum : Prop :=
  ∀ (a : ℕ) (l : List ℕ), risingFrom a l → a + gapsFrom a l = lastFrom a l

/-- In plain words: A wheel's comb counted up from 0 and its comb counted back from an even number
pick out the same split points exactly when the wheel divides the even number.

**The two combs coincide exactly when the wheel divides.** For a wheel `w`
and an even number `T` (any number works), "a multiple of the wheel counted from
0" and "a multiple counted back from `T`" pick out the same split points from 0
to `T` exactly when the wheel divides `T`. -/
def combs_coincide_iff : Prop :=
  ∀ w T : ℕ, (∀ x, x ≤ T → (w ∣ x ↔ w ∣ T - x)) ↔ w ∣ T

/-- In plain words: When the wheel does not divide the even number, its two combs share no split
point.

**Otherwise the two combs share no tooth.** When the wheel does not divide
`T`, no split point is a multiple counted from 0 and also a multiple counted back
from `T`. -/
def combs_apart : Prop :=
  ∀ w T x : ℕ, ¬ w ∣ T → x ≤ T → w ∣ x → ¬ w ∣ T - x

end RNS.GoldbachStacks
