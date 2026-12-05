import Mathlib

/-!
# OEIS A183910: Barker's conjectured g.f. and recurrence for the number of nondecreasing arrangements of n+2 numbers in 0..7 with each number being the sum mod 8 of two others

Source: https://oeis.org/A183910 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A183910: Number of nondecreasing arrangements of n+2 numbers in 0..7 with each number being the sum mod 8 of two others.
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Apr 06 2018: G.f.: x*(2 - 11*x + 56*x^2 - 85*x^3 + 102*x^4 - 231*x^5 + 302*x^6 - 129*x^7 - 44*x^8 + 49*x^9 - 10*x^10) / (1 - x)^8. a(n) = 8*a(n-1) - 28*a(n-2) + 56*a(n-3) - 70*a(n-4) + 56*a(n-5) - 28*a(n-6) + 8*a(n-7) - a(n-8) for n>11.

Formalization notes:
* Offset 1. An arrangement of n+2 numbers in 0..7 is a function s : Fin (n + 2) → Fin 8
  (position ↦ number). It is nondecreasing when s i ≤ s j for all positions i ≤ j. Each number
  is the sum mod 8 of two others: for every position i there are positions j and k, different
  from each other and from i, with s i = (s j + s k) mod 8 (computed on the values in ℕ).
  `a n` is the number of such arrangements s.
* The data begin 2, 5, 40, 207, 778, 2199, ..., matching the entry: n = 1, ..., 6 were checked
  by brute force over all arrangements with this definition, and the first 18 listed terms
  against an equivalent count over the multiplicities of 0, ..., 7. Reading the two others as
  two positions that may coincide (j = k allowed) gives 3, 23, 114, ... instead, so the two
  others are two distinct positions. The entry's example (the five solutions for n = 2, among
  them 0,0,4,4 and 2,2,4,6 and 2,4,6,6) agrees.
* The g.f. is the series Sum_{n ≥ 1} a(n) x^n (offset 1), written as `PowerSeries.mk` of
  n ↦ a(n). Its coefficient at x^0 is the value of the definition at n = 0, which counts
  arrangements of 2 numbers; there each number has only one other, so that value is 0 and the
  series is exactly the sum over n ≥ 1. The identity is stated over ℤ⟦X⟧ with the denominator
  (1 - x)^8 cleared; it has constant coefficient 1, a unit, so this is equivalent to the
  quotient form of the entry.
* The recurrence is stated in ℤ for every n > 11, as in the entry; then n - 8 ≥ 4, so the
  natural-number subtractions n - 1, ..., n - 8 are exact.
* The empirical formula a(n) = (1/5040)*n^7 + (1/120)*n^6 + (53/360)*n^5 + (17/12)*n^4 -
  (1313/720)*n^3 - (1777/40)*n^2 + (14876/105)*n - 83 for n>3 of the entry is not part of the conjectures
  quoted above and is not stated.
* Controls proved in the proof file from this definition: a(1), ..., a(15) =
  2, 5, 40, 207, 778, 2199, 5126, 10501, 19630, 34274, 56754, 90071, 138042, 205453, 298230,
  the entry's first fifteen terms.
-/

namespace OMA.S_oeis_a183910

open PowerSeries

/-- The arrangement s of N numbers in 0..7 is nondecreasing, and each of its numbers is the
sum mod 8 of two others (at two positions different from each other and from its own). -/
abbrev Good {N : ℕ} (s : Fin N → Fin 8) : Prop :=
  (∀ i j : Fin N, i ≤ j → s i ≤ s j) ∧
    ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      (s i : ℕ) = ((s j : ℕ) + (s k : ℕ)) % 8

/-- A183910: the number of nondecreasing arrangements of n+2 numbers in 0..7 with each number
being the sum mod 8 of two others. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin (n + 2) → Fin 8 => Good s)).card

/-- Barker's conjectures on A183910: the g.f.
x*(2 - 11*x + 56*x^2 - 85*x^3 + 102*x^4 - 231*x^5 + 302*x^6 - 129*x^7 - 44*x^8 + 49*x^9
- 10*x^10)/(1 - x)^8 of a(1), a(2), ..., with the denominator cleared, and the recurrence of
order 8 for n > 11. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 8 : PowerSeries ℤ) =
      X * (2 - 11 * X + 56 * X ^ 2 - 85 * X ^ 3 + 102 * X ^ 4 - 231 * X ^ 5 + 302 * X ^ 6
        - 129 * X ^ 7 - 44 * X ^ 8 + 49 * X ^ 9 - 10 * X ^ 10) ∧
    ∀ n : ℕ, 11 < n →
      (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4)
        + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  sorry

end OMA.S_oeis_a183910
