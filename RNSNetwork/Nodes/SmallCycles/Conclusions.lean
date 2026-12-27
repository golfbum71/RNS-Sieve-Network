/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Nodes.CollatzHub.Conclusions
import Mathlib.Data.Nat.Log

/-!
# SmallCycles — no small positive Collatz cycles

Stérin and Woods, *The Collatz process embeds a base conversion algorithm*
(arXiv 2007.06979), use the one-digit step `syr` of `CollatzHub` (halve an even
number, send an odd `x` to `(3x + 1)/2`). Their Definition 29: `x` generates a
small positive Collatz cycle if `syr^[m] x = x` with `0 < m ≤ ⌈log2 x⌉`. Their
Open Problem 3.2 asks to show there are none besides the trivial cycle.

Stated here: with `⌈log2 x⌉` read literally (`Nat.clog 2 x`), no positive `x`
generates a small positive cycle (`no_small_cycles`). The proof combines the cycle
equation (from `syr_landing`), the bound on the offset (the +1s count most when
the odd steps come last), a finite check, and one outside result taken as a named
hypothesis: Ellison's 1971 lower bound on `|2^x − 3^y|`, in the weakened whole-number
form `EllisonWeak` (Ellison's bound `2^x · e^(−x/10)` exceeds `2^x · (9/10)^x`, since
`e^(−1/10) > 9/10`).

The statement also follows from Belaga's 2003 bound on the largest element of a
cycle (Acta Arith. 106); this node gives an explicit, elementary proof of it.

Proofs: `RNSSolutions/SmallCycles.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.SmallCycles

open RNS.CollatzHub

/-- **Ellison's bound, weakened to whole numbers** (an outside result, taken as a
hypothesis). Ellison (1971): `|2^x − 3^y| > 2^x · e^(−x/10)` for every `x ≥ 12`
except `x = 13, 14, 16, 19, 27`, and every `y`. Since `e^(−1/10) > 9/10`, this gives
`10^x · (2^x − 3^y) > 18^x` whenever `3^y < 2^x`, which is the form used here. -/
def EllisonWeak : Prop :=
  ∀ x y : Nat, 12 ≤ x → x ≠ 13 → x ≠ 14 → x ≠ 16 → x ≠ 19 → x ≠ 27 →
    3 ^ y < 2 ^ x → 18 ^ x < 10 ^ x * (2 ^ x - 3 ^ y)

/-- In plain words: Assuming a weakened form of Ellison's bound, no positive number comes back to itself
after m halving-style Collatz steps, for any m from 1 up to the ceiling of log2 of the number (its
number of binary digits, or one less when the number is a power of 2) (Sterin-Woods Open Problem
3.2).

**No small positive Collatz cycles** (Stérin–Woods Open Problem 3.2, literal
reading), conditional on `EllisonWeak`: no `x` returns to itself after `m` one-digit
steps with `0 < m ≤ ⌈log2 x⌉`. -/
def no_small_cycles : Prop :=
  EllisonWeak → ∀ x m : Nat, 0 < m → m ≤ Nat.clog 2 x → syr^[m] x ≠ x

end RNS.SmallCycles
