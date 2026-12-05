import Mathlib

/-!
# A220037: minima over horizontal and diagonal neighbors of sorted 0..1 7 X n arrays

A220037(n) is the "Number of 7 X n arrays of the minimum value of corresponding elements and
their horizontal or diagonal neighbors in a random, but sorted with lexicographically
nondecreasing rows and nonincreasing columns, 0..1 7 X n array" (R. H. Hardin, Dec 03 2012;
row 7 of A220032), that is, the number of distinct 7 X n arrays `B` obtained as follows. Start
from a 0..1 7 X n array `A` that is sorted with lexicographically nondecreasing rows and
nonincreasing columns: reading each row left to right as a word, the rows are lexicographically
nondecreasing from top to bottom, and reading each column top to bottom as a word, the columns
are lexicographically nonincreasing from left to right. Then `B i j` is the minimum of `A i j`
and of its horizontal neighbors `(i, j ± 1)` and its diagonal neighbors `(i - 1, j - 1)`,
`(i + 1, j + 1)` that lie inside the array.

Reading of the definition: this is the reading of the merged statement of the same table for
5 X n arrays, A220035 (and of A220033 for 3 X n): "diagonal" is the main-diagonal direction
(the antidiagonal neighbors `(i - 1, j + 1)`, `(i + 1, j - 1)` are used by sibling sequences such
as A219853). Entries are `Bool` with `false < true` (0 < 1); the minimum of 0..1 values is 1
exactly when all of them are 1. This reading reproduces the data: an enumeration of all 0..1
7 X n arrays with lexicographically nondecreasing rows, keeping the sorted ones and collecting
the distinct arrays of minima exactly as defined below, gives 8, 14, 36, 119, 297 for
n = 1, ..., 5, and a count of the same definition through the threshold description of sorted
arrays gives every listed term from n = 3 to n = 35.

The conjectures of the entry, quoted verbatim:
* R. H. Hardin: "Empirical: a(n) = (1/720)*n^6 - (7/240)*n^5 + (107/144)*n^4 - (209/48)*n^3 +
  (1609/45)*n^2 + (1913/60)*n - 813 for n>9."
* Colin Barker, Jul 30 2018: "G.f.: x*(8 - 42*x + 106*x^2 - 119*x^3 + 10*x^4 + 108*x^5 -
  123*x^6 + 58*x^7 + 36*x^8 - 68*x^9 + 33*x^10 - 10*x^11 - 2*x^12 + 10*x^13 - 3*x^14 - x^15) /
  (1 - x)^7." and "a(n) = 7*a(n-1) - 21*a(n-2) + 35*a(n-3) - 35*a(n-4) + 21*a(n-5) - 7*a(n-6) +
  a(n-7) for n>16."

Conventions: the offset is 1; `a 0` (the count of empty 7 X 0 arrays) is not a term of the
sequence and is set to 0 in the generating function, which has no constant term. Hardin's
formula is stated in `ℚ` for every n > 9, as in the entry; the g.f. is the ordinary one,
Sum_{n>=1} a(n) x^n, stated as an identity of formal power series over `ℚ` after multiplying
both sides by (1 - x)^7 (which has constant coefficient 1, so it is invertible); the recurrence is
stated in `ℤ` for every n > 16, as in the entry.

Source: https://oeis.org/A220037
Credit: @ZachL111
-/

namespace OMA.S_oeis_a220037

open PowerSeries

/-- A 0..1 array with 7 rows and `n` columns: `A i j` is the entry in row `i`, column `j`. -/
abbrev Grid (n : ℕ) := Fin 7 → Fin n → Bool

/-- Row `i` read left to right. -/
def row {n : ℕ} (A : Grid n) (i : Fin 7) : List Bool := List.ofFn (A i)

/-- Column `j` read top to bottom. -/
def col {n : ℕ} (A : Grid n) (j : Fin n) : List Bool := List.ofFn fun i => A i j

/-- Rows lexicographically nondecreasing top to bottom, columns lexicographically
nonincreasing left to right. -/
def IsSorted {n : ℕ} (A : Grid n) : Prop :=
  (∀ i i' : Fin 7, i ≤ i' → row A i ≤ row A i') ∧
    ∀ j j' : Fin n, j ≤ j' → col A j' ≤ col A j

instance {n : ℕ} (A : Grid n) : Decidable (IsSorted A) := by
  unfold IsSorted; infer_instance

/-- Cell `(i', j')` is `(i, j)` itself, a horizontal neighbor `(i, j ± 1)`, or a diagonal
neighbor `(i - 1, j - 1)` or `(i + 1, j + 1)`. -/
def Near {n : ℕ} (i i' : Fin 7) (j j' : Fin n) : Prop :=
  (i' = i ∧ (j' = j ∨ j'.val + 1 = j.val ∨ j'.val = j.val + 1)) ∨
    (i'.val + 1 = i.val ∧ j'.val + 1 = j.val) ∨
    (i'.val = i.val + 1 ∧ j'.val = j.val + 1)

instance {n : ℕ} (i i' : Fin 7) (j j' : Fin n) : Decidable (Near i i' j j') := by
  unfold Near; infer_instance

/-- The array of minima of each cell and its horizontal and diagonal neighbors. -/
def minArray {n : ℕ} (A : Grid n) : Grid n :=
  fun i j => decide (∀ i' : Fin 7, ∀ j' : Fin n, Near i i' j j' → A i' j' = true)

/-- The number of distinct arrays of minima over all sorted 0..1 7 X n arrays. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ.filter fun A : Grid n => IsSorted A).image minArray).card

/-- Hardin's empirical formula (n > 9), Barker's g.f. and Barker's recurrence (n > 16). -/
theorem main :
    (∀ n : ℕ, 9 < n → (a n : ℚ) = (1 / 720) * (n : ℚ) ^ 6 - (7 / 240) * (n : ℚ) ^ 5 +
      (107 / 144) * (n : ℚ) ^ 4 - (209 / 48) * (n : ℚ) ^ 3 + (1609 / 45) * (n : ℚ) ^ 2 +
      (1913 / 60) * (n : ℚ) - 813) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 7 =
      X * (8 - 42 * X + 106 * X ^ 2 - 119 * X ^ 3 + 10 * X ^ 4 + 108 * X ^ 5 - 123 * X ^ 6 +
        58 * X ^ 7 + 36 * X ^ 8 - 68 * X ^ 9 + 33 * X ^ 10 - 10 * X ^ 11 - 2 * X ^ 12 +
        10 * X ^ 13 - 3 * X ^ 14 - X ^ 15) ∧
    ∀ n : ℕ, 16 < n →
      (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) +
        21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  sorry

end OMA.S_oeis_a220037
