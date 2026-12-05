import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

/-!
# A parameter measures the number of entries close to zero?

Source: https://mathoverflow.net/questions/499148
Credit: @marcusbuffett

The sum of the squared entries gives the sharp upper bound below on the
number of nonzero entries of absolute value less than one. The bound is
attained even among nonnegative matrices. The empty matrix has count zero.
-/

namespace OMA.S_mo_499148

open scoped BigOperators

noncomputable def nearZero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p => A p.1 p.2 ≠ 0 ∧ |A p.1 p.2| < 1

def squareSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ p : Fin n × Fin n, A p.1 p.2 ^ 2

noncomputable def maxCount (n : ℕ) (E : ℝ) : ℕ :=
  if E = 0 then 0 else if E < ((n * n : ℕ) : ℝ) then n * n else n * n - 1

/-- For any positive matrix size and feasible squared norm, this is the exact maximum. -/
theorem main : ∀ (n : ℕ) (E : ℝ), 0 ≤ E →
    (∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, squareSum A = E →
      (nearZero A).card ≤ maxCount (n + 1) E) ∧
    (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ i j, 0 ≤ A i j) ∧ squareSum A = E ∧ (nearZero A).card = maxCount (n + 1) E) := by
  sorry

end OMA.S_mo_499148
