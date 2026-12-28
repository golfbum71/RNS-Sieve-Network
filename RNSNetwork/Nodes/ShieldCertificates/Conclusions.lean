/-
Copyright (c) 2026 Geoffrey Fischer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Fischer
-/
import RNSNetwork.Vocabulary

/-!
# ShieldCertificates — certifying primes, and why prime runs stop

If a set of wheels covers every prime up to the square root of the ceiling,
surviving them (no smaller wheel in the set divides the number) proves a number
from 2 up to the ceiling prime: for single numbers, evenly spaced runs in
either direction, and offset patterns. Conversely, a prime wheel that does not
divide the spacing must divide one term of any run as long as the wheel
itself; that caps the length of prime runs starting above the wheel, and forces
the Lagrange–Waring condition, with its one exception, on all prime runs. From
a cutoff to just below its square, a number is prime exactly when no wheel
below the cutoff divides it.

Proof: `RNSSolutions/ShieldCertificates.lean`. The certificate and window
claims assume `SquareRootShield.square_root_shield`; the two Lagrange–Waring
claims for real prime runs assume `Admissibility.ap_offsets_admissible_iff`;
the other obstruction claims rest on no other node. Metadata:
`formalization.yaml`.

Source of record: `rns_sieve_6.lean`, "Shield Certificates" sections.
-/

namespace RNS.ShieldCertificates

/-- In plain words: A number from 2 up to a ceiling is proved prime if no smaller wheel divides it, in
a set of wheels that includes every prime whose square is at most the ceiling.

**The shield certificate.** If a finite set of wheels contains every
prime whose square is at most the ceiling, then a number from 2 up to the
ceiling that no smaller wheel in the set divides is prime. -/
def prime_of_shield_cover : Prop :=
  ∀ (X n : Nat) (P : Finset Nat), 2 ≤ n → n ≤ X →
    (∀ q, q.Prime → q * q ≤ X → q ∈ P) → (∀ q ∈ P, q < n → ¬ q ∣ n) → n.Prime

/-- In plain words: If the ceiling is below the square of a bound, the wheels below that bound
include every prime whose square is at most the ceiling.

**The active wheels cover the ceiling.** When the ceiling is below the
square of the bound, every prime whose square is at most the ceiling is one
of the active wheels. -/
def active_primes_cover : Prop :=
  ∀ X L : Nat, X < L * L → ∀ q, q.Prime → q * q ≤ X → q ∈ active_primes L

/-- In plain words: The same certificate works for any finite list of numbers at once: if every number
in the list is from 2 up to the ceiling and survives the covering wheels, then every one is prime.

**The certificate for any finite family of numbers.** -/
def family_prime_of_shield_cover : Prop :=
  ∀ (ι : Type) (s : Finset ι) (f : ι → Nat) (X : Nat) (P : Finset Nat),
    (∀ q, q.Prime → q * q ≤ X → q ∈ P) → (∀ i ∈ s, 2 ≤ f i) → (∀ i ∈ s, f i ≤ X) →
    (∀ i ∈ s, ∀ q ∈ P, q < f i → ¬ q ∣ f i) → ∀ i ∈ s, (f i).Prime

/-- In plain words: The certificate for an evenly spaced run going up: if every term is at least 2 and
survives the wheels below the bound, and the last term is below the bound squared, then every term
is prime.

**Certifying a forward run** (a, a plus the spacing, …), given its last
term is within the ceiling. -/
def forward_ap_prime_of_active_shield : Prop :=
  ∀ a d k X L : Nat, X < L * L → a + (k - 1) * d ≤ X →
    (∀ i ∈ Finset.range k, 2 ≤ a + i * d) →
    (∀ i ∈ Finset.range k, ∀ q ∈ active_primes L, q < a + i * d → ¬ q ∣ a + i * d) →
    ∀ i ∈ Finset.range k, (a + i * d).Prime

/-- In plain words: The certificate for an evenly spaced run going down: if every term is at least 2
and survives the wheels below the bound, and the top term is below the bound squared, then every
term is prime.

**Certifying a backward run** (a, a minus the spacing, …), given its first
term is within the ceiling. -/
def backward_ap_prime_of_active_shield : Prop :=
  ∀ a d k X L : Nat, X < L * L → a ≤ X →
    (∀ i ∈ Finset.range k, 2 ≤ a - i * d) →
    (∀ i ∈ Finset.range k, ∀ q ∈ active_primes L, q < a - i * d → ¬ q ∣ a - i * d) →
    ∀ i ∈ Finset.range k, (a - i * d).Prime

/-- In plain words: The certificate for any pattern of offsets from a start: if every member is from 2
up to the ceiling, the ceiling is below the bound squared, and every member survives the wheels
below the bound, then every member is prime.

**Certifying an offset pattern** (a starting number plus each offset). -/
def tuple_prime_of_active_shield : Prop :=
  ∀ (n X L : Nat) (T : Finset Nat), X < L * L →
    (∀ t ∈ T, 2 ≤ n + t) → (∀ t ∈ T, n + t ≤ X) →
    (∀ t ∈ T, ∀ q ∈ active_primes L, q < n + t → ¬ q ∣ n + t) →
    ∀ t ∈ T, (n + t).Prime

/-- In plain words: A prime wheel that does not divide the spacing divides some term of any evenly
spaced run at least as long as the wheel.

**The wheel obstruction.** A prime wheel that does not divide the spacing
divides some term among any run at least as long as the wheel. -/
def ap_hits_wheel : Prop :=
  ∀ a d k q : Nat, q.Prime → ¬ q ∣ d → q ≤ k → ∃ i ∈ Finset.range k, q ∣ a + i * d

/-- In plain words: An evenly spaced run of primes that starts above a prime wheel not dividing
its spacing must be shorter than that wheel.

**Run-length bound.** An all-prime forward run starting above a prime
wheel that does not divide the spacing is shorter than that wheel. -/
def ap_prime_run_length_lt_of_lt_start : Prop :=
  ∀ a d k q : Nat, q.Prime → ¬ q ∣ d → q < a →
    (∀ i ∈ Finset.range k, (a + i * d).Prime) → k < q

/-- In plain words: In an evenly spaced run of primes, every prime below the run's length divides the
spacing. The length itself, when it is a prime, divides the spacing too, unless the run starts at
that very prime (as 3, 5, 7 does).

**Lagrange–Waring.** If every term of a forward run is prime, every prime up to
the run's length divides the spacing, with one exception: a length that is a
prime need not divide it when it is also the first term. The classical theorem
is about increasing runs; here a zero spacing (one prime repeated) is allowed
too, and every prime divides it. -/
def ap_prime_run_forces_divisibility : Prop :=
  ∀ a d k : Nat, (∀ i ∈ Finset.range k, (a + i * d).Prime) →
    ∀ p, p.Prime → p ≤ k → (p = k → a ≠ k) → p ∣ d

/-- In plain words: Between a cut-off and just below its square, a number is prime exactly when no
wheel below the cut-off divides it.

**The two-way window.** From the cutoff up to just below its square, a
number is prime exactly when no prime below the cutoff divides it. -/
def window_prime_iff : Prop :=
  ∀ cutoff n : Nat, cutoff ≤ n → n < cutoff * cutoff →
    (n.Prime ↔ ∀ q ∈ active_primes cutoff, ¬ q ∣ n)

/-- In plain words: When n and n + 2 both lie between a cut-off and just below its square, both are
prime exactly when no wheel below the cut-off divides either one.

**The two-way window for twin pairs.** -/
def window_twin_iff : Prop :=
  ∀ cutoff n : Nat, cutoff ≤ n → n + 2 < cutoff * cutoff →
    ((n.Prime ∧ (n + 2).Prime) ↔
      ((∀ q ∈ active_primes cutoff, ¬ q ∣ n) ∧ (∀ q ∈ active_primes cutoff, ¬ q ∣ n + 2)))

/-- In plain words: A prime wheel that does not divide the step divides some term of any evenly spaced
run going down that stays at or above zero, at least as long as the wheel.

**The wheel obstruction, backward.** -/
def backward_ap_hits_wheel : Prop :=
  ∀ top step count q : Nat, q.Prime → ¬ q ∣ step → q ≤ count →
    (count - 1) * step ≤ top → ∃ i ∈ Finset.range count, q ∣ top - i * step

/-- In plain words: An evenly spaced run of primes going down, whose bottom term is above a prime
wheel not dividing the step, is shorter than that wheel.

**Run-length bound, backward.** -/
def backward_ap_prime_run_length_lt_of_lt_bottom : Prop :=
  ∀ top step count q : Nat, q.Prime → ¬ q ∣ step → q < top - (count - 1) * step →
    (∀ i ∈ Finset.range count, (top - i * step).Prime) → count < q

/-- In plain words: In an evenly spaced run of primes going down, every prime below the run's length
divides the step. The length itself, when it is a prime, divides the step too, unless the run ends
at that very prime (as 7, 5, 3 does).

**Lagrange–Waring, backward.** The same theorem read from the top term down, so
the exception is about the bottom term. -/
def backward_ap_prime_run_forces_divisibility : Prop :=
  ∀ top step count : Nat, (∀ i ∈ Finset.range count, (top - i * step).Prime) →
    ∀ p, p.Prime → p ≤ count → (p = count → top - (count - 1) * step ≠ count) → p ∣ step

end RNS.ShieldCertificates
