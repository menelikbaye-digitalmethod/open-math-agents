import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# MathOverflow 443489: feasibility of strict triple inequalities

Source: Dmitry, "Techniques for solving linear inequalities",
https://mathoverflow.net/questions/443489
Catalogue: https://lefttosolve.com/p/mo-443489

For every finite system of inequalities 2*x_i < x_j+x_k or
2*x_i > x_j+x_k, with pairwise distinct indices in each constraint,
state a necessary and sufficient feasibility criterion: the coefficient
vectors have no nonzero nonnegative linear dependence.

Both directions of each inequality are allowed independently, and the
variables range over all real numbers. Repeated rows are immaterial.
This formalizes the main feasibility question; it does not assert the
optional ordered-variable/bracket characterization or an executable solver.
-/

open scoped BigOperators

namespace OMA.S_mo_443489

/-- A strict source inequality with three pairwise distinct indices.
`greater = false` means `2*x_i < x_j+x_k`; `true` means `>`. -/
structure TripleConstraint (n : ℕ) where
  i : Fin n
  j : Fin n
  k : Fin n
  greater : Bool
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  deriving DecidableEq

def TripleConstraint.Holds {n : ℕ} (c : TripleConstraint n) (x : Fin n → ℝ) : Prop :=
  if c.greater then x c.j + x c.k < 2 * x c.i
  else 2 * x c.i < x c.j + x c.k

/-- Coefficients after rewriting the constraint as `row · x < 0`. -/
def TripleConstraint.row {n : ℕ} (c : TripleConstraint n) : Fin n → ℝ :=
  fun l => (if c.greater then -1 else 1) *
    ((if l = c.i then 2 else 0) -
      (if l = c.j then 1 else 0) - (if l = c.k then 1 else 0))

noncomputable def coefficientRows {n : ℕ} (constraints : Finset (TripleConstraint n)) :
    Finset (Fin n → ℝ) := by
  classical
  exact constraints.image TripleConstraint.row

/-- The source system is feasible exactly when no nontrivial nonnegative
combination of its coefficient vectors vanishes. -/
theorem main :
    ∀ {n : ℕ} (constraints : Finset (TripleConstraint n)),
    (∃ x : Fin n → ℝ, ∀ c ∈ constraints, c.Holds x) ↔
      ¬ ∃ w : (Fin n → ℝ) → ℝ,
        (∀ a ∈ coefficientRows constraints, 0 ≤ w a) ∧
        (∃ a ∈ coefficientRows constraints, w a ≠ 0) ∧
        (∑ a ∈ coefficientRows constraints, w a • a) = 0 := by
  sorry

end OMA.S_mo_443489
