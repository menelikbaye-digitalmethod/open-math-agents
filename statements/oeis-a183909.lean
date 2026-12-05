import Mathlib

/-!
# OEIS A183909: Barker's conjectured g.f. and recurrence for the number of nondecreasing arrangements of n+2 numbers in 0..6 with each number being the sum mod 7 of two others

Source: https://oeis.org/A183909 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A183909: Number of nondecreasing arrangements of n+2 numbers in 0..6 with each number being the sum mod 7 of two others.
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Apr 06 2018: G.f.: x*(1 - 6*x + 36*x^2 - 32*x^3 - 20*x^4 + 3*x^5 + 40*x^6 - 16*x^7 - 9*x^8 + 4*x^9) / (1 - x)^7. a(n) = 7*a(n-1) - 21*a(n-2) + 35*a(n-3) - 35*a(n-4) + 21*a(n-5) - 7*a(n-6) + a(n-7) for n>10.

Formalization notes:
* Offset 1. An arrangement of n+2 numbers in 0..6 is a function s : Fin (n + 2) → Fin 7
  (position ↦ number). It is nondecreasing when s i ≤ s j for all positions i ≤ j. Each number
  is the sum mod 7 of two others: for every position i there are positions j and k, different
  from each other and from i, with s i = (s j + s k) mod 7 (computed on the values in ℕ).
  `a n` is the number of such arrangements s.
* The data begin 1, 1, 22, 136, 470, 1193, ..., matching the entry: n = 1, ..., 6 were checked
  by brute force over all arrangements with this definition, and the first 20 listed terms
  against an equivalent count over the multiplicities of 0, ..., 6. Reading the two others as
  two positions that may coincide (j = k allowed) gives 3, 28, 123, ... instead, so the two
  others are two distinct positions. The entry's example (the one solution for n = 2, namely
  0,0,0,0) agrees.
* The g.f. is the series Sum_{n ≥ 1} a(n) x^n (offset 1), written as `PowerSeries.mk` of
  n ↦ a(n). Its coefficient at x^0 is the value of the definition at n = 0, which counts
  arrangements of 2 numbers; there each number has only one other, so that value is 0 and the
  series is exactly the sum over n ≥ 1. The identity is stated over ℤ⟦X⟧ with the denominator
  (1 - x)^7 cleared; it has constant coefficient 1, a unit, so this is equivalent to the
  quotient form of the entry.
* The recurrence is stated in ℤ for every n > 10, as in the entry; then n - 7 ≥ 4, so the
  natural-number subtractions n - 1, ..., n - 7 are exact.
* The empirical formula a(n) = (1/720)*n^6 + (11/240)*n^5 + (89/144)*n^4 + (209/48)*n^3 -
  (13003/360)*n^2 + (531/10)*n + 12 for n>3 of the entry is not part of the conjectures
  quoted above and is not stated.
* Controls proved in the proof file from this definition: a(1), ..., a(13) =
  1, 1, 22, 136, 470, 1193, 2525, 4752, 8238, 13438, 20912, 31340, 45538, the entry's first
  thirteen terms.
-/

namespace OMA.S_oeis_a183909

open PowerSeries

/-- The arrangement s of N numbers in 0..6 is nondecreasing, and each of its numbers is the
sum mod 7 of two others (at two positions different from each other and from its own). -/
abbrev Good {N : ℕ} (s : Fin N → Fin 7) : Prop :=
  (∀ i j : Fin N, i ≤ j → s i ≤ s j) ∧
    ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      (s i : ℕ) = ((s j : ℕ) + (s k : ℕ)) % 7

/-- A183909: the number of nondecreasing arrangements of n+2 numbers in 0..6 with each number
being the sum mod 7 of two others. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin (n + 2) → Fin 7 => Good s)).card

/-- Barker's conjectures on A183909: the g.f.
x*(1 - 6*x + 36*x^2 - 32*x^3 - 20*x^4 + 3*x^5 + 40*x^6 - 16*x^7 - 9*x^8 + 4*x^9)/(1 - x)^7 of
a(1), a(2), ..., with the denominator cleared, and the recurrence of order 7 for n > 10. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 7 : PowerSeries ℤ) =
      X * (1 - 6 * X + 36 * X ^ 2 - 32 * X ^ 3 - 20 * X ^ 4 + 3 * X ^ 5 + 40 * X ^ 6
        - 16 * X ^ 7 - 9 * X ^ 8 + 4 * X ^ 9) ∧
    ∀ n : ℕ, 10 < n →
      (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4)
        + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  sorry

end OMA.S_oeis_a183909
