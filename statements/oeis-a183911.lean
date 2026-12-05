import Mathlib

/-!
# OEIS A183911: Barker's conjectured g.f. and recurrence for the number of nondecreasing arrangements of n+2 numbers in 0..8 with each number being the sum mod 9 of two others

Source: https://oeis.org/A183911 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A183911: Number of nondecreasing arrangements of n+2 numbers in 0..8 with each number being the sum mod 9 of two others.
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Apr 06 2018: G.f.: x*(1 - 5*x + 31*x^2 + 12*x^3 - 80*x^4 - 116*x^5 + 327*x^6 - 120*x^7 - 147*x^8 + 120*x^9 - 20*x^10 - 2*x^11) / (1 - x)^9. a(n) = 9*a(n-1) - 36*a(n-2) + 84*a(n-3) - 126*a(n-4) + 126*a(n-5) - 84*a(n-6) + 36*a(n-7) - 9*a(n-8) + a(n-9) for n>12.

Formalization notes:
* Offset 1. An arrangement of n+2 numbers in 0..8 is a function s : Fin (n + 2) → Fin 9
  (position ↦ number). It is nondecreasing when s i ≤ s j for all positions i ≤ j. Each number
  is the sum mod 9 of two others: for every position i there are positions j and k, different
  from each other and from i, with s i = (s j + s k) mod 9 (computed on the values in ℕ).
  `a n` is the number of such arrangements s.
* The data begin 1, 4, 31, 231, 1093, 3631, ..., matching the entry: n = 1, ..., 5 were checked
  by brute force over all arrangements with this definition, and the first 18 listed terms
  against an equivalent count over the multiplicities of 0, ..., 8. Reading the two others as
  two positions that may coincide (j = k allowed) gives 4, 36, 203, ... instead, so the two
  others are two distinct positions. The entry's example (the four solutions for n = 2:
  0,3,3,6 and 0,0,0,0 and 3,3,6,6 and 0,3,6,6) agrees.
* The g.f. is the series Sum_{n ≥ 1} a(n) x^n (offset 1), written as `PowerSeries.mk` of
  n ↦ a(n). Its coefficient at x^0 is the value of the definition at n = 0, which counts
  arrangements of 2 numbers; there each number has only one other, so that value is 0 and the
  series is exactly the sum over n ≥ 1. The identity is stated over ℤ⟦X⟧ with the denominator
  (1 - x)^9 cleared; it has constant coefficient 1, a unit, so this is equivalent to the
  quotient form of the entry.
* The recurrence is stated in ℤ for every n > 12, as in the entry; then n - 9 ≥ 4, so the
  natural-number subtractions n - 1, ..., n - 9 are exact.
* The empirical formula a(n) = (1/40320)*n^8 + (13/10080)*n^7 + (83/2880)*n^6 + (13/36)*n^5 +
  (15967/5760)*n^4 - (45839/1440)*n^3 + (59583/1120)*n^2 + (20743/168)*n - 297 for n>3 of the
  entry is not part of the conjectures
  quoted above and is not stated.
* Controls proved in the proof file from this definition: a(1), ..., a(17) =
  1, 4, 31, 231, 1093, 3631, 9576, 21660, 43980, 82453, 145376, 244106, 393876, 614764, 932833,
  1381461, 2002881, the entry's first seventeen terms.
-/

namespace OMA.S_oeis_a183911

open PowerSeries

/-- The arrangement s of N numbers in 0..8 is nondecreasing, and each of its numbers is the
sum mod 9 of two others (at two positions different from each other and from its own). -/
abbrev Good {N : ℕ} (s : Fin N → Fin 9) : Prop :=
  (∀ i j : Fin N, i ≤ j → s i ≤ s j) ∧
    ∀ i : Fin N, ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      (s i : ℕ) = ((s j : ℕ) + (s k : ℕ)) % 9

/-- A183911: the number of nondecreasing arrangements of n+2 numbers in 0..8 with each number
being the sum mod 9 of two others. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun s : Fin (n + 2) → Fin 9 => Good s)).card

/-- Barker's conjectures on A183911: the g.f.
x*(1 - 5*x + 31*x^2 + 12*x^3 - 80*x^4 - 116*x^5 + 327*x^6 - 120*x^7 - 147*x^8 + 120*x^9
- 20*x^10 - 2*x^11)/(1 - x)^9 of a(1), a(2), ..., with the denominator cleared, and the
recurrence of order 9 for n > 12. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 9 : PowerSeries ℤ) =
      X * (1 - 5 * X + 31 * X ^ 2 + 12 * X ^ 3 - 80 * X ^ 4 - 116 * X ^ 5 + 327 * X ^ 6
        - 120 * X ^ 7 - 147 * X ^ 8 + 120 * X ^ 9 - 20 * X ^ 10 - 2 * X ^ 11) ∧
    ∀ n : ℕ, 12 < n →
      (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4)
        + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  sorry

end OMA.S_oeis_a183911
