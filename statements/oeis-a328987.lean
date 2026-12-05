import Mathlib

/-!
# OEIS A328987: Barker's conjectured generating function and recurrence for the sequence C(n)

Source: https://oeis.org/A328987 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A328987: The sequence C(n) defined in the comments (A and B smallest missing numbers, offset 0).
The entry's definition (comments): "Define a triple of sequences A,B,C by A[0]=1, B[0]=2, C[0]=3;
for n>=1, A[n] = smallest missing number from the terms of A,B,C defined so far; B[n] = smallest
missing number from the terms of A,B,C defined so far; C[n] = n+A[n]+B[n]."

The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Nov 08 2019:
  G.f.: (3 + 7*x + 5*x^2 + 5*x^3 + 7*x^4 + 5*x^5 + 7*x^6 + 5*x^7 + 7*x^8 + 5*x^9 + 5*x^10 + 7*x^11
        + 2*x^12 - 2*x^20 + 2*x^21) / (1 - x - x^12 + x^13).
  a(n) = a(n-1) + a(n-12) - a(n-13) for n>21.

Formalization notes:
* "Smallest missing number": the smallest positive integer that is not among the terms defined so
  far (the sequences start 1, 2, 3, so the numbers in question are the positive integers; this is
  what gives the entry's example rows a: 1, 4, 6, 8, 11, ... and b: 2, 5, 7, 9, 12, ...). It is
  `smallestMissing l`, the infimum in ℕ of the set of m > 0 that are not in the list `l`.
* `terms n` is the list of all terms A[i], B[i], C[i] with i ≤ n, the newest first. In step n + 1
  the term A[n+1] is the smallest number missing from `terms n`; B[n+1] is defined after A[n+1],
  so "the terms defined so far" then include A[n+1], and B[n+1] is the smallest number missing
  from `A[n+1] :: terms n`; C[n+1] = (n+1) + A[n+1] + B[n+1].
* `a n` is C[n], the head of `terms n`. Offset 0, as in the entry: a(0) = 3, a(1) = 10, a(2) = 15.
* The g.f. is stated in ℤ⟦X⟧ with the denominator cleared:
  (∑ a(n) X^n) * (1 - X - X^12 + X^13) = the numerator polynomial.
* The recurrence is stated in ℤ for every n > 21, the entry's range.
* Both of Barker's conjectures are stated, as one conjunction. The entry's separate asymptotic
  conjecture a(n) ~ 35*n/6 (Stefano Spezia, 2021) is not part of this statement.
* Controls for the proof file: the 55 listed terms a(0), ..., a(54) = 3, 10, 15, 20, 27, 32, 39,
  44, 51, 56, 61, 68, 73, ..., 307, 312, 319.
-/

namespace OMA.S_oeis_a328987

/-- The smallest positive integer that does not occur in the list `l`. -/
noncomputable def smallestMissing (l : List ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ m ∉ l}

/-- All terms A[i], B[i], C[i] with i ≤ n, the newest first: A[0] = 1, B[0] = 2, C[0] = 3, and
for n ≥ 1, A[n] is the smallest number missing from the terms defined so far, B[n] the smallest
number missing once A[n] is defined as well, and C[n] = n + A[n] + B[n]. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | n + 1 =>
    let A := smallestMissing (terms n)
    let B := smallestMissing (A :: terms n)
    (n + 1 + A + B) :: B :: A :: terms n

/-- A328987: a(n) = C[n], the term defined last among those of `terms n`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).headD 0

open PowerSeries in
/-- Barker's conjectures: the generating function
(3 + 7*x + 5*x^2 + 5*x^3 + 7*x^4 + 5*x^5 + 7*x^6 + 5*x^7 + 7*x^8 + 5*x^9 + 5*x^10 + 7*x^11
+ 2*x^12 - 2*x^20 + 2*x^21) / (1 - x - x^12 + x^13), with the denominator cleared, and the recurrence
a(n) = a(n-1) + a(n-12) - a(n-13) for n > 21. -/
theorem main :
    (PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X - X ^ 12 + X ^ 13) =
      3 + 7 * X + 5 * X ^ 2 + 5 * X ^ 3 + 7 * X ^ 4 + 5 * X ^ 5 + 7 * X ^ 6 + 5 * X ^ 7 +
        7 * X ^ 8 + 5 * X ^ 9 + 5 * X ^ 10 + 7 * X ^ 11 + 2 * X ^ 12 - 2 * X ^ 20 + 2 * X ^ 21) ∧
    ∀ n : ℕ, 21 < n → (a n : ℤ) = a (n - 1) + a (n - 12) - a (n - 13) := by
  sorry

end OMA.S_oeis_a328987
