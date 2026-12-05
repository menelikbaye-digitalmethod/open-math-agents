import Mathlib

/-!
# OEIS A183907: Barker's conjectured g.f. and recurrence for the number of nondecreasing arrangements of n+2 numbers in 0..4 with each number being the sum mod 5 of two others

Source: https://oeis.org/A183907 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A183907: Number of nondecreasing arrangements of n+2 numbers in 0..4 with each number being the sum mod 5 of two others.
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Apr 05 2018: G.f.: x*(1 - 3*x + 20*x^2 - 24*x^3 + 3*x^4 + 4*x^5) / (1 - x)^5. a(n) = 5*a(n-1) - 10*a(n-2) + 10*a(n-3) - 5*a(n-4) + a(n-5) for n>6.

Formalization notes:
* Offset 1. An arrangement of n+2 numbers in 0..4 is a function s : Fin (n + 2) → Fin 5
  (position ↦ number). It is nondecreasing when s i ≤ s j for all positions i ≤ j. Each number
  is the sum mod 5 of two others: for every position i there are positions j and k, different
  from each other and from i, with s i = (s j + s k) mod 5 (computed on the values in ℕ).
  `a n` is the number of such arrangements s.
* The data begin 1, 2, 20, 66, 148, 275, ..., matching the entry: n = 1, ..., 6 were checked by
  brute force over all arrangements with this definition, and the 40 listed terms against an
  equivalent count over the multiplicities of 0, ..., 4. Reading the two others as two
  positions that may coincide (j = k allowed) gives 5, 22, 60, ... instead, so the two others
  are two distinct positions. The entry's example (the two solutions for n = 2, namely
  0,0,0,0 and 1,2,3,4) agrees.
* The g.f. is the series Sum_{n ≥ 1} a(n) x^n (offset 1), written as `PowerSeries.mk` of
  n ↦ a(n). Its coefficient at x^0 is the value of the definition at n = 0, which counts
  arrangements of 2 numbers; there each number has only one other, so that value is 0 and the
  series is exactly the sum over n ≥ 1. The identity is stated over ℤ⟦X⟧ with the denominator
  (1 - x)^5 cleared; it has constant coefficient 1, a unit, so this is equivalent to the
  quotient form of the entry.
* The recurrence is stated in ℤ for every n > 6, as in the entry; then n - 5 ≥ 2, so the
  natural-number subtractions n - 1, ..., n - 5 are exact.
* The empirical formula a(n) = (1/24)*n^4 + (3/4)*n^3 + (119/24)*n^2 - (95/4)*n + 23 for n>1
  of the entry is not part of the conjectures quoted above and is not stated.
* Controls proved in the proof file from this definition: a(1), ..., a(9) =
  1, 2, 20, 66, 148, 275, 457, 705, 1031, the entry's first nine terms.
-/

namespace OMA.S_oeis_a183907

open PowerSeries

/-- The arrangement s of N numbers in 0..4 is nondecreasing, and each of its numbers is the
sum mod 5 of two others (at two positions different from each other and from its own). -/
abbrev Good {N : ℕ} (s : Fin N → Fin 5) : Prop :=
  (∀ i j : Fin N, i ≤ j → s i ≤ s j) ∧
    ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      (s i : ℕ) = ((s j : ℕ) + (s k : ℕ)) % 5

/-- A183907: the number of nondecreasing arrangements of n+2 numbers in 0..4 with each number
being the sum mod 5 of two others. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin (n + 2) → Fin 5 => Good s)).card

/-- Barker's conjectures on A183907: the g.f.
x (1 - 3x + 20x^2 - 24x^3 + 3x^4 + 4x^5)/(1 - x)^5 of a(1), a(2), ..., with the denominator
cleared, and the recurrence of order 5 for n > 6. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 5 : PowerSeries ℤ) =
      X * (1 - 3 * X + 20 * X ^ 2 - 24 * X ^ 3 + 3 * X ^ 4 + 4 * X ^ 5) ∧
    ∀ n : ℕ, 6 < n →
      (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  sorry

end OMA.S_oeis_a183907
