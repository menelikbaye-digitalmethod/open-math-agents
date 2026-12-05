import Mathlib

/-!
# OEIS A183901: Barker's conjectured generating function and linear recurrence for the number of nondecreasing arrangements of n+3 numbers in 0..6 with each number being the sum mod 7 of three others

Source: https://oeis.org/A183901 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A183901: Number of nondecreasing arrangements of n+3 numbers in 0..6 with each number being the sum mod 7 of three others.
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Apr 05 2018:
  G.f.: x*(1 - 6*x + 150*x^2 - 302*x^3 - 72*x^4 + 649*x^5 - 548*x^6 + 60*x^7 + 102*x^8 - 33*x^9) / (1 - x)^7.
  a(n) = 7*a(n-1) - 21*a(n-2) + 35*a(n-3) - 35*a(n-4) + 21*a(n-5) - 7*a(n-6) + a(n-7) for n>10.

Formalization notes:
* Offset 1, as in the entry (data: 1, 1, 136, 664, 1720, 3491, 6263, 10400, ...). The value `a 0`
  is the count for 3 numbers; the entry does not list it and the statement never uses it: the
  generating function takes coefficient 0 at n = 0, and the recurrence for n > 10 only reaches
  down to a(4).
* An arrangement of n+3 numbers in 0..6 is `x 0, x 1, ..., x (n+2)` with values in `Fin 7`,
  that is a function `x : Fin (n + 3) → Fin 7`. Nondecreasing is `Monotone x`.
* "Each number being the sum mod 7 of three others": for every position `i` there are positions
  `j₁, j₂, j₃`, pairwise distinct and each different from `i`, with
  `(x j₁ + x j₂ + x j₃) mod 7 = x i`, the sum taken in `ℕ`. "Others" refers to other entries of
  the arrangement, so the three positions differ from `i` and from each other, while the values
  there may coincide. This is the reading that gives the entry's data: counting by it gives
  1, 1, 136, 664, 1720, 3491, ... (checked against the entry's first fourteen terms).
* The g.f. is the ordinary generating function Sum_{n>=1} a(n) x^n, written as
  `PowerSeries.mk` of the function that is 0 at n = 0 and a(n) for n ≥ 1. The entry's quotient
  is stated over `ℤ⟦X⟧` cross-multiplied by the denominator `(1 - x)^7`, which is invertible
  there (constant coefficient 1), so nothing is lost.
* The recurrence is stated in `ℤ` for every n > 10, as in the entry; for such n the subtractions
  `n - 1, ..., n - 7` in `ℕ` are exact.
* The entry's separate "Empirical" closed form for n > 3 is not part of Barker's conjectures and
  is not stated here.
* Controls proved in the proof file from this definition: a(1) = 1, a(2) = 1, a(3) = 136,
  a(4) = 664, a(5) = 1720, a(6) = 3491, a(7) = 6263, a(8) = 10400, a(9) = 16357, a(10) = 24694.
-/

namespace OMA.S_oeis_a183901

open PowerSeries

/-- A nondecreasing arrangement `x 0 ≤ x 1 ≤ ... ≤ x (N - 1)` of numbers in `0..6` in which each
number is the sum mod 7 of three others: of the entries at three pairwise distinct positions, all
different from its own position. -/
def Good {N : ℕ} (x : Fin N → Fin 7) : Prop :=
  Monotone x ∧
    ∀ i : Fin N, ∃ j₁ j₂ j₃ : Fin N, j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      ((x j₁ : ℕ) + (x j₂ : ℕ) + (x j₃ : ℕ)) % 7 = (x i : ℕ)

/-- A183901(n): the number of nondecreasing arrangements of `n + 3` numbers in `0..6` with each
number being the sum mod 7 of three others. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {x : Fin (n + 3) → Fin 7 // Good x}

/-- Barker's conjectures for A183901: the generating function
`x*(1 - 6*x + 150*x^2 - 302*x^3 - 72*x^4 + 649*x^5 - 548*x^6 + 60*x^7 + 102*x^8 - 33*x^9)/(1 - x)^7`,
and the recurrence
`a(n) = 7*a(n-1) - 21*a(n-2) + 35*a(n-3) - 35*a(n-4) + 21*a(n-5) - 7*a(n-6) + a(n-7)` for
`n > 10`. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - X) ^ 7 : PowerSeries ℤ) =
      X * (1 - 6 * X + 150 * X ^ 2 - 302 * X ^ 3 - 72 * X ^ 4 + 649 * X ^ 5 - 548 * X ^ 6 +
        60 * X ^ 7 + 102 * X ^ 8 - 33 * X ^ 9) ∧
    ∀ n : ℕ, 10 < n →
      (a n : ℤ) = 7 * (a (n - 1) : ℤ) - 21 * (a (n - 2) : ℤ) + 35 * (a (n - 3) : ℤ) -
        35 * (a (n - 4) : ℤ) + 21 * (a (n - 5) : ℤ) - 7 * (a (n - 6) : ℤ) + (a (n - 7) : ℤ) := by
  sorry

end OMA.S_oeis_a183901
