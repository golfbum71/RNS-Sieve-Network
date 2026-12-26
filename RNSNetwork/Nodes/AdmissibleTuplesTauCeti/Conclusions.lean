/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.Primorial

/-!
# AdmissibleTuplesTauCeti — admissible patterns and the W-trick (outside source)

Tau Ceti (the AI-written Lean library of the Tau Ceti project) proves, in
`TauCeti/NumberTheory/Admissible/` and `TauCeti/NumberTheory/Primorial.lean`:
a pattern of offsets need only be checked on the wheels no larger than its
number of offsets; a pattern whose shifts are all prime infinitely often must
be admissible; the prime k-tuples conjecture implies infinitely many twin
primes; an admissible pattern has a shift, below any nonzero cycle, whose
every offset is open on that whole cycle (the W-trick); and a number survives
every wheel up to m exactly when it shares no factor with the primorial of m.

Tau Ceti builds with the Lean module system and a different toolchain cadence,
so its definitions `IsAdmissible`, `primeTranslates` and
`PrimeTuplesConjecture` and its statements are copied here word for word,
each statement taken as a named hypothesis. Nothing is proved here.

Source: TauCetiProject/TauCeti at tag `main-2026-12-25`
(commit f4d86a5ada6bf2f8ccef9ea25041e6aafa12a58b).

No proof file: the claims are an outside source.
Metadata: `formalization.yaml`.
-/

open Finset

namespace RNS.AdmissibleTuplesTauCeti

/-- A finite set `H` of natural numbers is admissible if for every prime `p`
there is a residue class `a` modulo `p` that contains no element of `H`.
Copied from Tau Ceti (`TauCeti.SieveMaynard.IsAdmissible`). -/
def IsAdmissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ h ∈ H, ¬h ≡ a [MOD p]

/-- The set of natural numbers `n` such that `n + h` is prime for every
`h ∈ H`. Copied from Tau Ceti (`TauCeti.SieveMaynard.primeTranslates`). -/
def primeTranslates (H : Finset ℕ) : Set ℕ :=
  {n | ∀ h ∈ H, (n + h).Prime}

/-- In plain words: every admissible pattern of offsets has infinitely many
starting points at which all its offsets are prime.

The **prime `k`-tuples conjecture**, as Tau Ceti states it
(`TauCeti.SieveMaynard.PrimeTuplesConjecture`). An open statement: written out,
never claimed. -/
def PrimeTuplesConjecture : Prop :=
  ∀ H : Finset ℕ, IsAdmissible H → (primeTranslates H).Infinite

/-- In plain words: for any pattern of offsets you pick, it is admissible
exactly when, on each prime wheel no larger than the number of offsets, the
offsets cover fewer positions than the wheel has.

**Finite criterion for admissibility** (outside source; word for word Tau
Ceti's `TauCeti.SieveMaynard.isAdmissible_iff_card_image_mod_lt`, with its
section variable `H` written out). -/
def admissible_iff_card_image_mod_lt : Prop :=
  ∀ H : Finset ℕ,
    IsAdmissible H ↔ ∀ p : ℕ, p.Prime → p ≤ #H → #(H.image (· % p)) < p

/-- In plain words: if a pattern you pick has infinitely many starting points
at which all its offsets are prime, then the pattern is admissible.

**Admissibility is necessary** (outside source; word for word Tau Ceti's
`TauCeti.SieveMaynard.isAdmissible_of_infinite_primeTranslates`, with its
section variable `H` written out). -/
def admissible_of_infinite_prime_translates : Prop :=
  ∀ H : Finset ℕ, (primeTranslates H).Infinite → IsAdmissible H

/-- In plain words: if the prime k-tuples conjecture holds, there are
infinitely many twin primes.

(Outside source; word for word Tau Ceti's
`TauCeti.SieveMaynard.PrimeTuplesConjecture.infinite_setOf_twin_prime`, with
the conjecture written as a hypothesis.) -/
def prime_tuples_infinite_twins : Prop :=
  PrimeTuplesConjecture → {n : ℕ | n.Prime ∧ (n + 2).Prime}.Infinite

/-- In plain words: for any admissible pattern you pick and any nonzero cycle
length m you pick, some starting point below m makes every offset share no
factor with m.

**The W-trick shift** (outside source; word for word Tau Ceti's
`TauCeti.SieveMaynard.IsAdmissible.exists_lt_forall_coprime`, with `H` and the
hypothesis written out). -/
def admissible_exists_coprime_shift : Prop :=
  ∀ H : Finset ℕ, IsAdmissible H → ∀ {m : ℕ}, m ≠ 0 →
    ∃ v, v < m ∧ ∀ h ∈ H, (v + h).Coprime m

/-- In plain words: for any number n and any bound m you pick, n shares no
factor with the primorial of m exactly when no prime wheel up to m blocks n.

**Coprimality to a primorial** (outside source; word for word Tau Ceti's
`Nat.coprime_primorial_iff`). -/
def coprime_primorial_iff : Prop :=
  ∀ {n m : ℕ}, n.Coprime (primorial m) ↔ ∀ p : ℕ, p.Prime → p ≤ m → ¬p ∣ n

end RNS.AdmissibleTuplesTauCeti
