/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# TwinIndexForms — the twin index and the forms 6xy ± x ± y

Multiplying two numbers written on a cycle of length `x`, each as a turn count
and a balanced remainder, the turn counts carry into the product's turn count:
`(x a + a₁)(x b + b₁) = x (x a b + a b₁ + b a₁) + a₁ b₁`
(`balanced_product`). With `x = 6` and remainders `±1` this says exactly where
a product of two 6n±1 numbers lands, so the index `m` of the pair
`6m - 1, 6m + 1` is a twin index exactly when it is not of any of the forms
`6xy + x + y`, `6xy - x - y`, `6xy + x - y` with `x, y` at least 1
(`twin_index_iff`). Hence the twin prime conjecture is equivalent to:
infinitely many indices avoid all three forms (`twin_conjecture_iff`).

The characterization is Jon Perry's (OEIS A002822, 2002), rediscovered by
F. Balestrieri (arXiv:1106.6050, 2011), whose Theorem 1.1 is
`twin_conjecture_iff`. The balanced-remainder multiplication rule is a
standard identity; Geoffrey Fischer found it independently while building the
6n±1 framework, and reading it as the index doing the carrying is this
network's.

Proof: `RNSSolutions/TwinIndexForms.lean`. Metadata: `formalization.yaml`.
-/

namespace RNS.TwinIndexForms

/-- In plain words: Multiplying two numbers each written as (turns × cycle + remainder) gives turns x a
b + a b1 + b a1 and remainder a1 b1, for any cycle length, as an identity before the remainder
product is carried.

**Balanced product.** For any cycle length `x`, turn counts `a, b` and
remainders `a₁, b₁`, the product's turn count is `x a b + a b₁ + b a₁` and its
remainder is `a₁ b₁` (before any carrying of `a₁ b₁`). -/
def balanced_product : Prop :=
  ∀ x a b a₁ b₁ : Int,
    (x * a + a₁) * (x * b + b₁) = x * (x * a * b + a * b₁ + b * a₁) + a₁ * b₁

/-- `m` is of one of the three forms `6xy + x + y`, `6xy - x - y`,
`6xy + x - y` with `x, y` at least 1. -/
def in_forms (m : Nat) : Prop :=
  ∃ x y : Nat, 1 ≤ x ∧ 1 ≤ y ∧
    ((m : Int) = 6 * x * y + x + y ∨ (m : Int) = 6 * x * y - x - y ∨
      (m : Int) = 6 * x * y + x - y)

/-- In plain words: For any position m from 1 on, the numbers 6m − 1 and 6m + 1 are both prime
exactly when m cannot be written as 6xy + x + y, 6xy − x − y or 6xy + x − y with x and y at
least 1.

**Twin index.** For `m` from 1 on, `6m - 1` and `6m + 1` are both prime
exactly when `m` is of none of the three forms. -/
def twin_index_iff : Prop :=
  ∀ m : Nat, 1 ≤ m → (((6 * m - 1).Prime ∧ (6 * m + 1).Prime) ↔ ¬ in_forms m)

/-- The twin prime conjecture: twin pairs beyond every bound. Stated, never
claimed. -/
def twin_prime_conjecture : Prop :=
  ∀ N : Nat, ∃ p : Nat, N ≤ p ∧ p.Prime ∧ (p + 2).Prime

/-- Infinitely many indices avoid all three forms. Stated, never claimed. -/
def infinitely_many_free_indices : Prop :=
  ∀ N : Nat, ∃ m : Nat, N ≤ m ∧ 1 ≤ m ∧ ¬ in_forms m

/-- In plain words: There are infinitely many twin primes exactly when infinitely many positions m
avoid all three of those forms (Balestrieri, Theorem 1.1).

**Balestrieri's Theorem 1.1.** The twin prime conjecture holds exactly when
infinitely many indices avoid all three forms. -/
def twin_conjecture_iff : Prop :=
  twin_prime_conjecture ↔ infinitely_many_free_indices

end RNS.TwinIndexForms
