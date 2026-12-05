import Mathlib

/-!
# OEIS A225977: Hardin's degree-9 formula and Barker's g.f. and recurrence for the number of n X 3 binary arrays that become sorted after adding at most two 1s

Source: https://oeis.org/A225977 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A225977: Number of n X 3 binary arrays whose sum with another n X 3 binary array
containing no more than two 1s has rows and columns in lexicographically nondecreasing order.
(R. H. Hardin, May 22 2013; column 3 of A225982; offset 1; data 8, 48, 252, 1178, 4722, 16361,
49811, 135672, ...)

The conjectures, as the entry gives them:
* "Empirical: a(n) = (1/4320)*n^9 + (23/6720)*n^8 + (5/336)*n^7 - (1/288)*n^6 + (659/1440)*n^5
  + (443/2880)*n^4 + (80/27)*n^3 - (6203/1008)*n^2 + (2459/140)*n - 6 for n>1." (Hardin)
* Conjectures from Colin Barker, Sep 05 2018:
  "G.f.: x*(8 - 32*x + 132*x^2 - 142*x^3 + 202*x^4 - 25*x^5 - 165*x^6 + 163*x^7 - 72*x^8 +
  16*x^9 - x^10) / (1 - x)^10."
  "a(n) = 10*a(n-1) - 45*a(n-2) + 120*a(n-3) - 210*a(n-4) + 252*a(n-5) - 210*a(n-6) +
  120*a(n-7) - 45*a(n-8) + 10*a(n-9) - a(n-10) for n>11."

Formalization notes:
* Offset 1, as in the entry. `a 0` (the empty array, counted once) is used nowhere: the formula
  is stated for n > 1, the g.f. has coefficient 0 at x^0, and the recurrence for n > 11 involves
  a(n-10), ..., a(n) with n - 10 ≥ 2.
* A binary n X 3 array is `B : Fin n → Fin 3 → Fin 2`: `B i j` is the entry in row `i` (counted
  from the top) and column `j` (counted from the left). All arrays are distinct objects.
* "Another n X 3 binary array containing no more than two 1s": an array `C` of the same type
  with `ones C ≤ 2`, where `ones C` is the number of cells of `C` holding 1.
* "Sum": the entrywise sum in the integers, `(B i j).val + (C i j).val`, an array with entries
  in 0..2 (not the sum mod 2). The entry does not say which sum is meant; its data decide it:
  an exhaustive enumeration of the definitions below gives 8, 48, 252, 1178 for n = 1..4, the
  entry's terms, a transfer-automaton count of the same definition gives all 101 terms of the
  entry's b-file, and the seven 3 X 3 arrays shown in the entry are all counted, while the sum
  mod 2 gives 8, 63, 422, 2342.
* "Rows and columns in lexicographically nondecreasing order" (`Sorted`): going down, the rows
  of the sum (words read left to right) are nondecreasing in the lexicographic order,
  `Monotone (fun i => toLex (S i))`; going right, its columns (words read top to bottom) are
  nondecreasing in the lexicographic order, `Monotone (fun j => toLex (fun i => S i j))`.
  `toLex` is Mathlib's `Pi.Lex` order: the first position where two words differ decides.
* `a n` is the number of binary n X 3 arrays `B` for which such a `C` exists.
* Hardin's formula is stated in `ℚ` for every n > 1, the range the entry gives (it fails at
  n = 1, where it gives 9 and a(1) = 8).
* The g.f. is the ordinary generating function Sum_{n>=1} a(n) x^n, as an identity of formal
  power series over `ℚ` with the denominator `(1 - x)^10` multiplied out; the coefficient of
  x^0 is 0 because the offset is 1.
* The recurrence is stated in `ℤ` for every n > 11, the range the entry gives.
* Controls proved in the proof file from these definitions: a(1), ..., a(11) = 8, 48, 252,
  1178, 4722, 16361, 49811, 135672, 336189, 768900, 1642668.
-/

namespace OMA.S_oeis_a225977

/-- Rows (read left to right) lexicographically nondecreasing from top to bottom, and columns
(read top to bottom) lexicographically nondecreasing from left to right. -/
def Sorted {n : ℕ} (S : Fin n → Fin 3 → ℕ) : Prop :=
  Monotone (fun i => toLex (S i)) ∧ Monotone (fun j => toLex (fun i => S i j))

/-- The number of cells of the binary array `C` that hold a 1. -/
def ones {n : ℕ} (C : Fin n → Fin 3 → Fin 2) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin 3 => C p.1 p.2 = 1)).card

/-- A225977(n): the number of binary n X 3 arrays `B` such that for some binary n X 3 array `C`
with at most two 1s the entrywise sum `B + C` is sorted. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun B : Fin n → Fin 3 → Fin 2 =>
    ∃ C : Fin n → Fin 3 → Fin 2, ones C ≤ 2 ∧
      Sorted (fun i j => (B i j).val + (C i j).val))).card

open PowerSeries in
/-- Hardin's empirical formula of degree 9 for `n > 1`, Barker's generating function
`x(8 - 32*x + 132*x^2 - 142*x^3 + 202*x^4 - 25*x^5 - 165*x^6 + 163*x^7 - 72*x^8 + 16*x^9 - x^10)
/(1 - x)^10`, and Barker's recurrence of order 10 for `n > 11`. -/
theorem main :
    (∀ n : ℕ, 1 < n →
      (a n : ℚ) = (1 / 4320) * (n : ℚ) ^ 9 + (23 / 6720) * (n : ℚ) ^ 8 + (5 / 336) * (n : ℚ) ^ 7 -
        (1 / 288) * (n : ℚ) ^ 6 + (659 / 1440) * (n : ℚ) ^ 5 + (443 / 2880) * (n : ℚ) ^ 4 +
        (80 / 27) * (n : ℚ) ^ 3 - (6203 / 1008) * (n : ℚ) ^ 2 + (2459 / 140) * (n : ℚ) - 6) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 10 =
        X * (8 - 32 * X + 132 * X ^ 2 - 142 * X ^ 3 + 202 * X ^ 4 - 25 * X ^ 5 - 165 * X ^ 6 +
          163 * X ^ 7 - 72 * X ^ 8 + 16 * X ^ 9 - X ^ 10) ∧
    (∀ n : ℕ, 11 < n → (a n : ℤ) = 10 * a (n - 1) - 45 * a (n - 2) + 120 * a (n - 3) -
      210 * a (n - 4) + 252 * a (n - 5) - 210 * a (n - 6) + 120 * a (n - 7) - 45 * a (n - 8) +
      10 * a (n - 9) - a (n - 10)) := by
  sorry

end OMA.S_oeis_a225977
