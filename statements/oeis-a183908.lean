import Mathlib

/-!
# OEIS A183908: Barker's conjectured g.f. and recurrence for the number of nondecreasing arrangements of n+2 numbers in 0..5 with each number being the sum mod 6 of two others

Source: https://oeis.org/A183908 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A183908: Number of nondecreasing arrangements of n+2 numbers in 0..5 with each number being the sum mod 6 of two others.
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Apr 06 2018: G.f.: x*(2 - 4*x + 19*x^2 - 18*x^3 - 10*x^4 + 11*x^5 + 5*x^6 - 4*x^7) / (1 - x)^6. a(n) = 6*a(n-1) - 15*a(n-2) + 20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6) for n>8.

Formalization notes:
* Offset 1. An arrangement of n+2 numbers in 0..5 is a function s : Fin (n + 2) → Fin 6
  (position ↦ number). It is nondecreasing when s i ≤ s j for all positions i ≤ j. Each number
  is the sum mod 6 of two others: for every position i there are positions j and k, different
  from each other and from i, with s i = (s j + s k) mod 6 (computed on the values in ℕ).
  `a n` is the number of such arrangements s.
* The data begin 2, 8, 37, 124, 309, 637, ..., matching the entry: n = 1, ..., 5 were checked by
  brute force over all arrangements with this definition, and the first 18 listed terms against an
  equivalent count over the multiplicities of 0, ..., 5. Reading the two others as two
  positions that may coincide (j = k allowed) gives 5, 18, 64, ... instead, so the two others
  are two distinct positions. The entry's example (the eight solutions for n = 2, among them
  0,0,3,3 and 2,2,4,4 and 1,3,4,5) agrees.
* The g.f. is the series Sum_{n ≥ 1} a(n) x^n (offset 1), written as `PowerSeries.mk` of
  n ↦ a(n). Its coefficient at x^0 is the value of the definition at n = 0, which counts
  arrangements of 2 numbers; there each number has only one other, so that value is 0 and the
  series is exactly the sum over n ≥ 1. The identity is stated over ℤ⟦X⟧ with the denominator
  (1 - x)^6 cleared; it has constant coefficient 1, a unit, so this is equivalent to the
  quotient form of the entry.
* The recurrence is stated in ℤ for every n > 8, as in the entry; then n - 6 ≥ 3, so the
  natural-number subtractions n - 1, ..., n - 6 are exact.
* The empirical formula a(n) = (1/120)*n^5 + (5/24)*n^4 + (49/24)*n^3 - (29/24)*n^2 -
  (461/20)*n + 43 for n>2 of the entry is not part of the conjectures quoted above and is not
  stated.
* Controls proved in the proof file from this definition: a(1), ..., a(11) =
  2, 8, 37, 124, 309, 637, 1163, 1953, 3085, 4650, 6753, the entry's first eleven terms.
-/

namespace OMA.S_oeis_a183908

open PowerSeries

/-- The arrangement s of N numbers in 0..5 is nondecreasing, and each of its numbers is the
sum mod 6 of two others (at two positions different from each other and from its own). -/
abbrev Good {N : ℕ} (s : Fin N → Fin 6) : Prop :=
  (∀ i j : Fin N, i ≤ j → s i ≤ s j) ∧
    ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      (s i : ℕ) = ((s j : ℕ) + (s k : ℕ)) % 6

/-- A183908: the number of nondecreasing arrangements of n+2 numbers in 0..5 with each number
being the sum mod 6 of two others. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin (n + 2) → Fin 6 => Good s)).card

/-- Barker's conjectures on A183908: the g.f.
x*(2 - 4*x + 19*x^2 - 18*x^3 - 10*x^4 + 11*x^5 + 5*x^6 - 4*x^7)/(1 - x)^6 of a(1), a(2), ..., with
the denominator cleared, and the recurrence of order 6 for n > 8. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 6 : PowerSeries ℤ) =
      X * (2 - 4 * X + 19 * X ^ 2 - 18 * X ^ 3 - 10 * X ^ 4 + 11 * X ^ 5 + 5 * X ^ 6
        - 4 * X ^ 7) ∧
    ∀ n : ℕ, 8 < n →
      (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4)
        + 6 * a (n - 5) - a (n - 6) := by
  sorry

end OMA.S_oeis_a183908
