import Mathlib

/-!
# OEIS A183899: Barker's conjectured generating function and linear recurrence for the number of nondecreasing arrangements of n+3 numbers in 0..4 with each number being the sum mod 5 of three others

Source: https://oeis.org/A183899 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A183899: Number of nondecreasing arrangements of n+3 numbers in 0..4 with each number being the sum mod 5 of three others.
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Apr 05 2018:
  G.f.: x*(1 + 51*x^2 - 116*x^3 + 74*x^4 - 2*x^5 - 5*x^6 - 2*x^7) / (1 - x)^5.
  a(n) = 5*a(n-1) - 10*a(n-2) + 10*a(n-3) - 5*a(n-4) + a(n-5) for n>8.

Formalization notes:
* Offset 1, as in the entry (data: 1, 5, 66, 174, 329, 539, 815, 1169, ...). The value `a 0` is
  the count for 3 numbers; the entry does not list it and the statement never uses it: the
  generating function takes coefficient 0 at n = 0, and the recurrence for n > 8 only reaches
  down to a(4).
* An arrangement of n+3 numbers in 0..4 is `x 0, x 1, ..., x (n+2)` with values in `Fin 5`,
  that is a function `x : Fin (n + 3) → Fin 5`. Nondecreasing is `Monotone x`.
* "Each number being the sum mod 5 of three others": for every position `i` there are positions
  `j₁, j₂, j₃`, pairwise distinct and each different from `i`, with
  `(x j₁ + x j₂ + x j₃) mod 5 = x i`, the sum taken in `ℕ`. "Others" refers to other entries of
  the arrangement, so the three positions differ from `i` and from each other, while the values
  there may coincide. This is the reading that gives the entry's data: counting by it gives
  1, 5, 66, 174, 329, ..., and for n = 2 exactly the five arrangements the entry lists
  (0 1 3 3 4, 0 1 2 2 4, 0 2 3 4 4, 0 1 1 2 3, 0 0 0 0 0).
* The g.f. is the ordinary generating function Sum_{n>=1} a(n) x^n, written as
  `PowerSeries.mk` of the function that is 0 at n = 0 and a(n) for n ≥ 1. The entry's quotient
  is stated over `ℤ⟦X⟧` cross-multiplied by the denominator `(1 - x)^5`, which is invertible
  there (constant coefficient 1), so nothing is lost.
* The recurrence is stated in `ℤ` for every n > 8, as in the entry; for such n the subtractions
  `n - 1, ..., n - 5` in `ℕ` are exact.
* The entry's separate "Empirical" closed form for n > 3 is not part of Barker's conjectures and
  is not stated here.
* Controls proved in the proof file from this definition: a(1) = 1, a(2) = 5, a(3) = 66,
  a(4) = 174, a(5) = 329, a(6) = 539, a(7) = 815, a(8) = 1169.
-/

namespace OMA.S_oeis_a183899

open PowerSeries

/-- A nondecreasing arrangement `x 0 ≤ x 1 ≤ ... ≤ x (N - 1)` of numbers in `0..4` in which each
number is the sum mod 5 of three others: of the entries at three pairwise distinct positions, all
different from its own position. -/
def Good {N : ℕ} (x : Fin N → Fin 5) : Prop :=
  Monotone x ∧
    ∀ i : Fin N, ∃ j₁ j₂ j₃ : Fin N, j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      ((x j₁ : ℕ) + (x j₂ : ℕ) + (x j₃ : ℕ)) % 5 = (x i : ℕ)

/-- A183899(n): the number of nondecreasing arrangements of `n + 3` numbers in `0..4` with each
number being the sum mod 5 of three others. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {x : Fin (n + 3) → Fin 5 // Good x}

/-- Barker's conjectures for A183899: the generating function
`x*(1 + 51*x^2 - 116*x^3 + 74*x^4 - 2*x^5 - 5*x^6 - 2*x^7)/(1 - x)^5`, and the recurrence
`a(n) = 5*a(n-1) - 10*a(n-2) + 10*a(n-3) - 5*a(n-4) + a(n-5)` for `n > 8`. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) ^ 5 : PowerSeries ℤ) =
      X * (1 + 51 * X ^ 2 - 116 * X ^ 3 + 74 * X ^ 4 - 2 * X ^ 5 - 5 * X ^ 6 - 2 * X ^ 7) ∧
    ∀ n : ℕ, 8 < n →
      (a n : ℤ) = 5 * (a (n - 1) : ℤ) - 10 * (a (n - 2) : ℤ) + 10 * (a (n - 3) : ℤ) -
        5 * (a (n - 4) : ℤ) + (a (n - 5) : ℤ) := by
  sorry

end OMA.S_oeis_a183899
