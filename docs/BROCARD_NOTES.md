# Brocard's conjecture in wheel terms — where each idea meets a known method

Brocard's conjecture: between the squares of two consecutive primes (from 3
on) there are at least four primes. It is open. In this network it appears in
[`GapConjectures`](nodes/GapConjectures.md) as a conjecture that would follow
from a survivor bound nobody has proved.

On 2026-11-11 the conjecture was worked through in wheel terms, starting from
Geoffrey Fischer's own picture of it. Three of his ideas turned out, within a
step or two, to be methods the sieve literature already has under other
names. This page records each idea in its own words first, then the standard
name, then what is the same and what is different, so that a reader (and any
later session) knows which parts of the road are already mapped.

Nothing on this page is a proof of Brocard's conjecture. The exact statements
below are plain logic; the one step that would finish the argument (called
Step C here) is open.

## The picture

- **Window:** the numbers strictly between the base prime's square and the
  next prime's square.
- **Slots (columns):** the window numbers on the 6n−1 and 6n+1 columns
  (wheels 2 and 3 are left out).
- **Wheels (rows):** the primes from 5 up to the base prime, each locked at
  its position at the base prime's square. A wheel puts a mark in every slot
  it divides.
- **Total row:** the number of marks in each slot. A slot totals zero exactly
  when it is prime, because every composite below the next prime's square has
  a wheel as a factor. Brocard's conjecture is therefore: the total row always
  has four or more zeros.
- **Wheel kinds:** *small* (the wheel's square is at most the window length),
  *medium* (not small, and the wheel's cube is below the next prime's
  square), *large* (the rest).
- **Leftover slot:** a slot no small wheel marks.
- **Lone mark:** a mark that is the only one in its slot.

## The three ideas and their standard names

### 1. The grid — Legendre's sieve

**The idea.** Roll every wheel out in its own row across the window, mark
where it blocks, add up each column, and count the zeros.

**Standard name.** The sieve of Eratosthenes on the window, counted the way
Legendre counted it: zeros = slots − marks + meetings of two wheels −
meetings of three + …, an alternating sum over sets of wheels. Stopping the
sum early gives a guaranteed minimum or maximum (Brun's method).

**The same.** The grid is the sieve; the alternating count is Legendre's
formula. At base prime 101: 135 − 133 + 56 − 17 = 41, and the next term
(+1) gives the true 42.

**Different here.** The wheels are locked at their exact positions at the
square, so every term is an exact count for this one window, where the
published method uses a proportional share plus an error. Tests found no
counting advantage from the square start (real windows ranked the same as
random windows of the same length), and the alternating sum can only be made
rigid for the small wheels.

**In the network.** [`BrunPureSieve`](nodes/BrunPureSieve.md) (the
alternating sum, exact when carried all the way, and its early-stopping
inequalities), [`SurvivorCount`](nodes/SurvivorCount.md),
[`ShieldCertificates`](nodes/ShieldCertificates.md) (zero means prime below
the next prime's square).

### 2. Lone marks — Buchstab's identity

**The idea.** Cover the medium and large rows. The slots still at zero are
the leftover slots. Uncover the rows again: a leftover slot is either still
zero (a prime), or it is blocked. Among the blocked ones, those blocked by a
single wheel carry a lone mark, and that wheel times a prime partner is the
slot.

**Standard name.** Buchstab's identity: the survivors of the small wheels
equal the primes plus, for each larger wheel, the positions it is the first
to block. In the window it reads

> leftover slots = primes + one-wheel labels + two-wheel labels,

and the one-wheel labels are exactly the lone marks in the medium and large
rows.

**The same.** The identity itself. It balanced exactly for every base prime
from 5 to 1,300 (at 101: 70 = 42 + 28 + 0; at 1,019: 543 = 290 + 247 + 6).

**Different here.** Each blocked leftover slot has exactly one label (unique
factorization), each wheel's partners form one unbroken run of consecutive
numbers, and that run is shorter than the wheel itself. So the window fails
exactly when the labels number at least the leftover count minus three
(Step B, true for every prime, not only twins). What is missing is Step C: a
ceiling on the labels of at most the leftover count minus four.

**In the network.** [`BuchstabIdentity`](nodes/BuchstabIdentity.md) proves
the identity for any finite sets of prime wheels. Step B is not yet a node.

### 3. The medium-wheel split — the factor-shape split of Harman's sieve

**The idea.** Sort the wheels by size against the window (small, medium,
large) and sort the blocked leftover slots by which wheels can lead them. No
leftover slot has four prime factors, so each is a prime, one wheel times a
prime, or two wheels times a prime; and only a medium wheel can be the
smallest factor of a three-factor slot.

**Standard name.** Harman's sieve: apply Buchstab's identity repeatedly,
split the result into pieces by the sizes of the prime factors, give a count
for the pieces that can be counted, and drop (with the right sign) the pieces
that cannot. Baker, Harman and Pintz used it to show that every window longer
than about the 0.525 power of its starting point holds a prime.

**The same.** The split by factor shape and by the size of the smallest
factor.

**Different here.** Harman's sieve has asymptotic counts for some pieces and
loses a known fraction on the rest; here every piece is exact for the one
window but none has a ceiling yet. The medium wheels cannot be dropped as
negligible: their share of the leftover slots grows (0% at 101, 9.4% at
1,019, 16.9% at 1,000,037).

**In the network.** [`AlmostPrimeWindow`](nodes/AlmostPrimeWindow.md) is the
two-factor case (all wheels below a cutoff, window up to the cutoff's cube);
[`ParityBarrier`](nodes/ParityBarrier.md) says why counting by sieve data
alone cannot separate the pieces.

## Where this leaves the Brocard work

- The road taken so far is the standard one. That is useful to know, not a
  failure: the exact statements (zero means prime, the three slot kinds, the
  identity, Step B) are correct and could become a node feeding
  `GapConjectures`.
- The published methods stop short of Brocard. A Brocard window is about the
  0.5 power of its starting point. Baker, Harman and Pintz (2001) reach
  0.525; a 2023 preprint of Runbo Li claims 0.52 by the same sieve. Even the
  Riemann Hypothesis does not quite reach 0.5.
- The one thing in the picture the published methods do not use is the fixed
  position of every wheel at the square. The tests so far show it gives exact
  positions but no extra primes, so a proof along this road would have to
  work as well for ordinary windows of the same length.
- Position-free ceilings for Step C are known to fail (the best possible
  ceiling from partner-range lengths alone stops working near base prime
  2,000). Whether a ceiling that uses the positions can work is not known.

## The window in formulas (2026-11-14)

On 2026-11-14 the window was worked through again, starting from Geoffrey
Fischer's multiplication-table picture: once the square is fixed, every mark
in the window is a wheel times a row, and the rows are numbers that came
before the window.

**The mark formula.** A wheel at a given distance below the base prime marks
the window at steps 1, 2, 3 and so on. Each mark is the square of (base prime
plus step) minus the square of (distance plus step). The mark is inside the
window exactly when twice the step times the wheel lies strictly between the
distance squared and the distance squared plus the window length. Standard
name: the difference of two squares (Fermat's factorization identity).

**The collision rule.** Two different wheels share a slot only at a multiple
of their product, and the remaining factor is at least 5. So two wheels whose
product is at least a fifth of the next prime's square never share a slot.
Standard name: one term of Legendre's formula.

**Three levels of wheel**, counting each blocked slot under its smallest
wheel. *Large* (cube at least the next prime's square): a mark is new exactly
when its row is prime. *Middle* (above the square root of the next prime,
cube below its square): new exactly when the row is a prime or a product of
two primes each at least the wheel. *Small* (up to the square root of the
next prime): the rest. Standard name: Buchstab's identity with the
factor-shape split of item 3 above, now with exact cutoffs.

These three are checked in Lean in
[`BrocardWindow`](nodes/BrocardWindow.md).

**The cycling-only prediction.** Keep only the shared-slot terms whose cycle
fits inside the window, each at its forced value. For twin primes the sum
collapses to a third of the window length times the sum of the reciprocals of
the primes between the base prime and the window length (plus a small Möbius
sum, minus one). Tested on all 2,992 twin windows with base prime from 11 to
300,000: the prediction exceeded the true count of primes only at bases 29
and 41 (by less than a twentieth of one prime); from 59 on it is always low,
and above 100,000 it is 86 to 89 percent of the true count. This is a test,
not a proof. That the true count stays near the prediction in every window
is open; a guaranteed floor of any fixed fraction would give Brocard's
conjecture from an explicit base prime on. The exact count per wheel, the
link from those counts to the primes of the window, and the closed form are
checked in Lean in [`BrocardPrediction`](nodes/BrocardPrediction.md); the
size of the prediction is still planned there.

**Where wheel counting stops.** A shared-slot count is forced only when the
product of the wheels is well below the window length. For the large wheels
near the base prime nothing is forced: asking whether a mark is wasted is the
same as asking whether its row is prime (the parity barrier,
[`ParityBarrier`](nodes/ParityBarrier.md)).

The arrangement by distance and step and the cycling-only prediction are
original to this project (Geoffrey Fischer, 2026-11-14); the identities and
the explicit estimates behind the prediction's size are not.

## Working rule recorded with these notes

When an idea is explored: test it on its own terms first and say whether it
holds; then name the known method it resembles, as a translation the author
can refuse; and keep "this is known to fail" separate from "no way to make it
work has been found".

## The square start and the exact error term (2026-12-02)

Node `BrocardPhases` (133). A slot is the base prime's square plus an offset.

**What the square start fixes, exactly.**

- *Hit rule.* A wheel hits a slot exactly when it divides its distance below
  the base prime, squared, plus the offset. (The difference-of-squares mark
  formula of `BrocardWindow`, read as a divisibility.)
- *Residue condition.* A wheel that hits a slot makes minus the offset a
  square on that wheel. When the offset is itself a square (4, 16, 36, …), a
  wheel leaving 3 on division by 4 (7, 11, 19, 23, …) can never hit that slot
  unless it divides the base prime and the root of the offset. This is a
  true filter on which wheels can reach which slot. It does not change how
  many slots each wheel hits: over the window that number is fixed by the
  wheel's spacing; the residue condition only says which ones.
- *Slot classes.* Every prime square from 5 on leaves 1 on division by 24, so
  the slot leaves the offset plus one. The slot is on the 6n±1 tracks
  exactly when the offset leaves 0 or 4 on division by 6. (Offsets 1, 2 and 3
  are never slots: the first two give even numbers, 2 gives a multiple of 3.)
- *Collision floor.* If two wheels share a slot and the smaller is the
  slot's smallest prime factor, the smaller one squared times the larger is below the window's top.
  So two wheels both above the two-thirds power of the next prime's square
  never share a slot unless a smaller wheel also divides it.

**The exact error term.** Count with all primes up to the base prime, 2 and 3
included. Legendre's formula at the two ends of the window, with every
rounded-down quotient written as the number minus its remainder over the
divisor, gives an identity:

> primes in the window = main term − phase error.

The *main term* is the window length less one, times the product over the
primes up to the base prime of one minus the reciprocal. The *phase error* is
a signed sum with one term for every set of primes up to the base prime: the
remainder of the window's top end (the next prime's square minus one) on the
set's product, less the remainder of the base prime's square on the same
product, over that product, with sign plus for an even set and minus for an
odd one. The square start enters only through the remainders of the base
prime's square.

Step C at one base prime is then exactly: **phase error ≤ main term − 4.**

Why this is not "one statement" in any useful sense yet:

- The phase error has one term for every set of primes up to the base prime:
  2 to the power 303 terms at base prime 2,000 (there are 303 primes below 2,000). Sets whose product is
  above the window's top contribute their full share of the main term back
  (both remainders are the numbers themselves), so most of the main term is
  cancelled inside the error term.
- The phase error is never small. Checked for every base prime up to 1,997
  (not a Lean claim): the phase error runs about 11 percent of the main term
  (average 10.7 percent for base primes above 1,000; highest 20.7 percent at
  base 137, window to 139 squared; lowest just below zero at base 59). That
  11 percent is Mertens' constant at work: the product of one minus each
  reciprocal is about 1.12 times the true density of primes (twice e to the
  minus Euler's constant times the log). So the needed inequality has room,
  about 89 percent of the main term, but it is a bound on a sum whose
  typical size is a fixed fraction of the main term, not an error that
  shrinks.
- Bounding the phase error by bounding each remainder separately gives back
  the position-free bound that failed near base prime 2,000.

What would move this: a way to group the sets of primes so that the
remainders of the base prime's square on their products cancel in blocks
whose sizes can be counted exactly. That is the open part, and the residue
condition does not supply it on its own.

### The Riemann hypothesis and the large-gap windows (2026-12-02)

The Riemann hypothesis was proved in Lean by Levent Alpöge (released
2026-11-20, certified by the Lean FRO and the Mathlib Initiative on
2026-11-21; node `AlpogeRH`). With it, the bound of Carneiro, Milinovich and
Soundararajan (node `PrimeGapCMS`, cited) puts a prime within 22/25 of the
square root times the log of any starting point from 4 on. Cutting a window
into four such stretches gives `BrocardPhases.large_gap_windows`: a window
longer than four times (22/25 × next prime × log of its square), plus 4,
holds four primes.

That covers only windows with unusually large gaps: 6 of the 1,228 windows
below 10,000 (the first is base 1,327, next prime 1,361), 99 of 9,591 below
100,000, and 1,041 of 78,497 below a million (about 1.3 percent). Brocard's
conjecture is therefore exactly Step C for the remaining windows, the ones
with ordinary or small gaps, twin-prime windows above all. Even the Riemann
hypothesis gives about the square root times a log, and the window is about
the square root: the missing log is the whole problem.

### Step C on the 6n±1 tracks (2026-12-02)

The same identity, counted one track at a time with wheels from 5 up
(`BrocardPhases.column_step_c`, resting on `Sawtooth.column_legendre_count`).

- **Slots, exactly.** Both squares leave 1 on division by 24, so 2 and 3 cause
  no rounding. The window has (next square − base square)/6 slots on the
  6n−1 track and one fewer on the 6n+1 track; the next square itself closes
  the 6n+1 run.
- **Per track:** primes on the track = slots × (product over the wheels from
  5 to the base prime of one minus the reciprocal) − track error.
- **Track error:** one term per set of wheels from 5 up: the slots divided by
  the set's product, less the number of the track's slots that product
  covers, with sign plus for an even set and minus for an odd one. The empty
  set's term is zero.
- **Brocard at one base prime:** the two track errors together at most the
  two main terms together minus 4.

The track error has a quarter as many terms as the all-numbers version
(2 and 3 are gone). Each term asks one concrete question: how many of the
track's slots does this product of wheels cover, compared with an even
share. Example (not a Lean claim): base 3,001, next 3,011 has 1,854 primes
on the 6n+1 track against a main term of about 2,102, and 1,856 on the
6n−1 track against about 2,102.

## Sources

- Legendre's sieve: <https://en.wikipedia.org/wiki/Legendre_sieve>
- Buchstab's identity: K. Ford, *Sieve Methods Lecture Notes* (Spring 2023),
  Lemma 3.8, <https://mail.ford126.web.illinois.edu/sieve2023.pdf>
- Harman's sieve: G. Harman, *Prime-Detecting Sieves*, London Mathematical
  Society Monographs 33, Princeton University Press, 2007.
- R. C. Baker, G. Harman, J. Pintz, "The difference between consecutive
  primes, II", Proc. London Math. Soc. (3) 83 (2001) 532–562,
  <https://doi.org/10.1112/plms/83.3.532>
- R. Li, "The number of primes in short intervals and numerical calculations
  for Harman's sieve" (preprint), <https://arxiv.org/abs/2308.04458>
- Brocard's conjecture: <https://en.wikipedia.org/wiki/Brocard%27s_conjecture>
- Fermat's factorization method:
  <https://en.wikipedia.org/wiki/Fermat%27s_factorization_method>
- J. B. Rosser, L. Schoenfeld, "Approximate formulas for some functions of
  prime numbers", Illinois J. Math. 6 (1962) 64–94 (Theorem 5).
- O. Ramaré's explicit bound on the sum of μ(n)/n, as recorded in H. A.
  Helfgott, "The ternary Goldbach problem", <https://arxiv.org/abs/1501.05438>,
  equation (2.21).
- O. Ramaré, S. Zuniga-Alterman, "From explicit estimates for the primes to
  explicit estimates for the Möbius function II",
  <https://arxiv.org/abs/2408.05969>

The window picture, the wheel and slot kinds, the labels and Step B are
original to this project (Geoffrey Fischer, 2026-11-11); the three methods
named above are not.

## The size of the prediction (2026-12-08)

Planned claim `cycling_prediction_size` in
[`BrocardPrediction`](nodes/BrocardPrediction.md). Re-derived; nothing here
is in Lean. Script: `scripts/brocard/prediction_size.py`.

**What the size is** (numerical, not a proof). For every twin window with
base prime from 5 to 200,000, the twin prediction is at least 1.64 times the
base prime over its log (lowest at base 113); the ratio rises slowly toward
about 1.85 (four thirds of the log of 4). So the natural claim is: the twin
prediction is at least the base prime over its log. This is about the
prediction only, not the true number of primes in the window.

**What has to be bounded.** The prediction is a third of the window length
times (the prime reciprocals above the base prime up to the window length,
plus the Möbius sum on the 6n±1 tracks up to the window length), minus one.
The reciprocals give about 1.4 over the log of the base prime; the track
Möbius sum must be shown smaller than that. Measured: its size times the log
stays below 0.64 for every length from 100 to 800,000.

**The route in the old plan fails.** Ramaré's bound for Möbius sums over
numbers coprime to a modulus (4/5 times the modulus over its totient, over
the log of the length divided by the modulus; as recorded in Helfgott,
arXiv 1501.05438, (1.25)) gives 2.4 over a log at modulus 6: larger than the
whole reciprocal sum, so no size at all.

**A route that works, from a base prime of about one million on.** The track
Möbius sum equals, exactly, the sum over the numbers k made only of 2s and 3s
of the ordinary Möbius sum up to the length over k, divided by k (the tracks
remove the wheels 2 and 3, and their removal factor is the sum over those k).
Bounding each ordinary sum by Ramaré's 0.03 over the log from 11,815 on, and
by 1 below that, together with Rosser and Schoenfeld's Theorem 5 for the
reciprocals, gives at base prime 10^6 a lower bound of 0.98 times the base
prime over its log, 1.55 at 10^8, and 1.6 to 1.7 beyond. Below about one
million the explicit bounds lose to the small terms, and a finite check up to
there is beyond the Lean kernel, so the claim has to be stated from an
explicit base prime on, with both estimates entering as named outside claims.

**Before it goes into Lean:** check against the papers the exact constants
and ranges of Rosser and Schoenfeld's Theorem 5 and of Ramaré's bound on the
ordinary Möbius sum (the 0.03 and 11,815 above are quoted from memory), then
fix the cutoff. The identity over the numbers made of 2s and 3s and the
explicit logs make this a multi-session item.
