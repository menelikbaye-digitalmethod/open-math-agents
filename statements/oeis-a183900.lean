import Mathlib

/-!
# OEIS A183900: Barker's conjectured generating function and linear recurrence for the number of nondecreasing arrangements of n+3 numbers in 0..5 with each number being the sum mod 6 of three others

Source: https://oeis.org/A183900 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A183900: Number of nondecreasing arrangements of n+3 numbers in 0..5 with each number being the sum mod 6 of three others.
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Apr 05 2018:
  G.f.: x*(3 + 6*x + 31*x^2 - 116*x^3 + 102*x^4 - 38*x^5 + 59*x^6 - 78*x^7 + 38*x^8 - 6*x^9) / (1 - x)^6.
  a(n) = 6*a(n-1) - 15*a(n-2) + 20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6) for n>10.

Formalization notes:
* Offset 1, as in the entry (data: 3, 24, 130, 364, 771, 1386, 2281, 3534, ...). The value `a 0`
  is the count for 3 numbers; the entry does not list it and the statement never uses it: the
  generating function takes coefficient 0 at n = 0, and the recurrence for n > 10 only reaches
  down to a(5).
* An arrangement of n+3 numbers in 0..5 is `x 0, x 1, ..., x (n+2)` with values in `Fin 6`,
  that is a function `x : Fin (n + 3) → Fin 6`. Nondecreasing is `Monotone x`.
* "Each number being the sum mod 6 of three others": for every position `i` there are positions
  `j₁, j₂, j₃`, pairwise distinct and each different from `i`, with
  `(x j₁ + x j₂ + x j₃) mod 6 = x i`, the sum taken in `ℕ`. "Others" refers to other entries of
  the arrangement, so the three positions differ from `i` and from each other, while the values
  there may coincide. This is the reading that gives the entry's data: counting by it gives
  3, 24, 130, 364, 771, 1386, ... (checked against the entry's first twenty terms).
* The g.f. is the ordinary generating function Sum_{n>=1} a(n) x^n, written as
  `PowerSeries.mk` of the function that is 0 at n = 0 and a(n) for n ≥ 1. The entry's quotient
  is stated over `ℤ⟦X⟧` cross-multiplied by the denominator `(1 - x)^6`, which is invertible
  there (constant coefficient 1), so nothing is lost.
* The recurrence is stated in `ℤ` for every n > 10, as in the entry; for such n the subtractions
  `n - 1, ..., n - 6` in `ℕ` are exact.
* The entry's separate "Empirical" closed form for n > 4 is not part of Barker's conjectures and
  is not stated here.
* Controls proved in the proof file from this definition: a(1) = 3, a(2) = 24, a(3) = 130,
  a(4) = 364, a(5) = 771, a(6) = 1386, a(7) = 2281, a(8) = 3534, a(9) = 5236, a(10) = 7492.
-/

namespace OMA.S_oeis_a183900

open PowerSeries

/-- A nondecreasing arrangement `x 0 ≤ x 1 ≤ ... ≤ x (N - 1)` of numbers in `0..5` in which each
number is the sum mod 6 of three others: of the entries at three pairwise distinct positions, all
different from its own position. -/
def Good {N : ℕ} (x : Fin N → Fin 6) : Prop :=
  Monotone x ∧
    ∀ i : Fin N, ∃ j₁ j₂ j₃ : Fin N, j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      ((x j₁ : ℕ) + (x j₂ : ℕ) + (x j₃ : ℕ)) % 6 = (x i : ℕ)

/-- A183900(n): the number of nondecreasing arrangements of `n + 3` numbers in `0..5` with each
number being the sum mod 6 of three others. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {x : Fin (n + 3) → Fin 6 // Good x}

/-- Barker's conjectures for A183900: the generating function
`x*(3 + 6*x + 31*x^2 - 116*x^3 + 102*x^4 - 38*x^5 + 59*x^6 - 78*x^7 + 38*x^8 - 6*x^9)/(1 - x)^6`,
and the recurrence `a(n) = 6*a(n-1) - 15*a(n-2) + 20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6)` for
`n > 10`. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) ^ 6 : PowerSeries ℤ) =
      X * (3 + 6 * X + 31 * X ^ 2 - 116 * X ^ 3 + 102 * X ^ 4 - 38 * X ^ 5 + 59 * X ^ 6 -
        78 * X ^ 7 + 38 * X ^ 8 - 6 * X ^ 9) ∧
    ∀ n : ℕ, 10 < n →
      (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 15 * (a (n - 2) : ℤ) + 20 * (a (n - 3) : ℤ) -
        15 * (a (n - 4) : ℤ) + 6 * (a (n - 5) : ℤ) - (a (n - 6) : ℤ) := by
  sorry

end OMA.S_oeis_a183900
