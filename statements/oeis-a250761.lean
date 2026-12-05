import Mathlib

/-!
# A250761: Number of (6+1) X (n+1) 0..2 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

Source: https://oeis.org/A250761
Credit: @Salofe

Conjectural formulas of the entry (offset 1, data 9585, 22197, 40023, 63063, 91317, ...):
* Empirical formula of the entry (R. H. Hardin, the author of the entry, Nov 27 2014):
  "Empirical: a(n) = 2607*n^2 + 4791*n + 2187."
* Conjectures from Colin Barker, Nov 18 2018:
  "G.f.: 3*x*(3195 - 2186*x + 729*x^2) / (1 - x)^3." and
  "a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) for n>3."

Formalization notes:
* An array is `x : Fin 7 → Fin (n + 1) → Fin 3`: `x i j` is the entry x(i,j) in row `i`
  (0..6, seven rows) and column `j` (0..n, n+1 columns), with value 0, 1 or 2. Entries are
  compared as integers. Arrays are counted as labelled objects (no symmetry is factored out).
* Nondecreasing along a line means that each term is at most the next one, so both conditions
  only compare neighbouring rows `i`, `i+1` (`i < 6`) and neighbouring columns `j`, `j+1`
  (`j < n`); in Lean row `i` is `i.castSucc`, row `i+1` is `i.succ`, and likewise for columns.
* "nondecreasing x(i,j)-x(i,j-1) in the i direction": for each column pair (j, j+1), the
  difference between the two columns does not decrease from row i to row i+1:
  x(i,j+1) - x(i,j) ≤ x(i+1,j+1) - x(i+1,j).
* "nondecreasing x(i,j)+x(i-1,j) in the j direction": for each row pair (i, i+1), the sum of
  the two rows does not decrease from column j to column j+1:
  x(i,j) + x(i+1,j) ≤ x(i,j+1) + x(i+1,j+1).
* Offset 1: the sequence starts at n = 1. The empirical formula is stated for n ≥ 1, the
  recurrence for n > 3 (as in the entry, over ℤ), and the generating function is the formal power
  series Sum_{n ≥ 1} a(n) x^n over ℚ (constant coefficient 0; the value `a 0` of the definition
  is not used there), with the division by (1 - x)^3 written as a product.
-/

namespace OMA.S_oeis_a250761

/-- The two conditions of the title for an array `x` with 7 rows and `n + 1` columns:
(difference) x(i,j+1) - x(i,j) ≤ x(i+1,j+1) - x(i+1,j) and
(sum) x(i,j) + x(i+1,j) ≤ x(i,j+1) + x(i+1,j+1), for all rows `i < 6` and columns `j < n`. -/
def IsValid (n : ℕ) (x : Fin 7 → Fin (n + 1) → Fin 3) : Prop :=
  (∀ i : Fin 6, ∀ j : Fin n,
      ((x i.castSucc j.succ : ℕ) : ℤ) - (x i.castSucc j.castSucc : ℕ) ≤
        ((x i.succ j.succ : ℕ) : ℤ) - (x i.succ j.castSucc : ℕ)) ∧
    (∀ i : Fin 6, ∀ j : Fin n,
      ((x i.castSucc j.castSucc : ℕ) : ℤ) + (x i.succ j.castSucc : ℕ) ≤
        ((x i.castSucc j.succ : ℕ) : ℤ) + (x i.succ j.succ : ℕ))

/-- a(n): the number of 7 X (n+1) arrays with entries in 0..2 satisfying both conditions. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin 7 → Fin (n + 1) → Fin 3 // IsValid n x}

/-- The empirical formula, Barker's generating function and Barker's recurrence. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = 2607 * n ^ 2 + 4791 * n + 2187) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - PowerSeries.X) ^ 3 =
      3 * PowerSeries.X * (3195 - 2186 * PowerSeries.X + 729 * PowerSeries.X ^ 2) ∧
    (∀ n : ℕ, 3 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)) := by
  sorry

end OMA.S_oeis_a250761
