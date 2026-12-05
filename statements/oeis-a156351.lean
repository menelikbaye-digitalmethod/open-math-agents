import Mathlib

/-!
# A156351: a(n) = Sum_{k=1..n} (-1)^K(k+1)*(K(k+1)-K(k)) where K(k) = A000002(k).

Source: https://oeis.org/A156351
Credit: @kristianstoyl

The conjecture listed in the entry (Jon Maiga, Dec 07 2021):
* a(n) = gcd(a(a(n-1)),2) + a(n-2) (conjectured).

A000002 (https://oeis.org/A000002) is the Kolakoski sequence: K(n) is the length of the n-th run;
K(1) = 1; the sequence consists just of 1's and 2's (1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, ...).

Conventions:
- The Kolakoski sequence is built run by run, as in the usual construction: the runs alternate
  between 1's and 2's, starting with a run of 1's, and the length of each run is the term of the
  sequence whose index is the number of that run. `kolRuns i` holds the first `i` runs; inside the
  construction, runs and positions are numbered from 0, so the length of run `i` is the term at
  position `i`. For the first two runs that term is not written yet when it is needed, so their
  lengths 1 and 2 are given explicitly (they are the terms K(1) = 1 and K(2) = 2 themselves).
  `K n` is the term K(n) with the OEIS offset 1.
- `a n` is the sum in the title, computed in the integers. Offset 1.
- In the conjecture, a(n-1) is used as an index; it is a positive integer for n >= 2 (all terms
  are nonnegative), and `(a (n - 1)).toNat` is that index as a natural number.
- The formula involves a(n-2), so with offset 1 it is stated for all n >= 3.

Data check: evaluated in Lean, `K 1, ..., K 50` are the first 50 terms of A000002, `a n` reproduces
all 74 terms of A156351 listed in the entry (n = 1..74), and the conjectured formula holds for
all 3 <= n < 200.
-/

namespace OMA.S_oeis_a156351

/-- The length of run number `i` (runs are numbered from 0), given the terms `f` known so far:
the first two runs have lengths 1 and 2 (the sequence starts 1, 2, 2), and from then on the length
of run `i` is the term at position `i` (positions are numbered from 0). -/
def runLen (i : ℕ) (f : ℕ → ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then 2 else f i

/-- The symbol of run number `i`: runs alternate 1, 2, 1, 2, ... -/
def runSym (i : ℕ) : ℕ :=
  if i % 2 = 0 then 1 else 2

/-- The first `i` runs of the Kolakoski sequence: `(kolRuns i).1` is their total length and
`(kolRuns i).2 p` is the term at position `p` (numbered from 0) for `p` below that length
(and 0 for larger `p`). -/
def kolRuns : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (0, fun _ => 0)
  | i + 1 =>
    match kolRuns i with
    | (s, f) => (s + runLen i f, fun p => if s ≤ p ∧ p < s + runLen i f then runSym i else f p)

/-- The Kolakoski sequence A000002, offset 1: K(1), K(2), ... = 1, 2, 2, 1, 1, 2, 1, 2, 2, ...
(the first `n` runs contain at least `n` terms). -/
def K (n : ℕ) : ℕ :=
  (kolRuns n).2 (n - 1)

/-- A156351(n) = Sum_{k=1..n} (-1)^K(k+1)*(K(k+1)-K(k)). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ K (k + 1) * ((K (k + 1) : ℤ) - (K k : ℤ))

theorem main : ∀ n : ℕ, 3 ≤ n → a n = (Int.gcd (a (a (n - 1)).toNat) 2 : ℤ) + a (n - 2) := by
  sorry

end OMA.S_oeis_a156351
