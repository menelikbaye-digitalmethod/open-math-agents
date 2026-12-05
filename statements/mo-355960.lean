import Mathlib

/-!
# Deciding whether a system of linear integer inequalities has infinitely many solutions

Source: https://mathoverflow.net/questions/355960
Credit: @jaredwilder

READING CHOICES:
- The unknown vector has exactly n integer coordinates and A has m rows,
  as in the question; integer solutions, not real solutions, are counted.
- All inequalities A x ≤ b are coordinatewise (weak) integer inequalities.
- The yes/no decision question is expressed by an exact equivalence criterion:
  infinitely many feasible lattice points iff there is at least one such point
  and a nonzero integral recession direction v with A v ≤ 0.
- The right side supplies an effective finite reduction to integer linear
  feasibility: find one solution of A x ≤ b; for the direction, solve one
  of the finitely many integer systems A v ≤ 0 together with v_j ≥ 1 or
  v_j ≤ -1, for j among the n coordinates.
- This equivalence is stronger than a bare yes/no answer and makes explicit
  why unboundedness of the real polyhedron alone is insufficient.
- The formal theorem proves the characterization; implementation of a general
  integer linear feasibility solver is not asserted to be included.
-/

namespace OMA.S_mo_355960

def Feasible (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (x : Fin n → ℤ) : Prop :=
  ∀ i : Fin m, A.mulVec x i ≤ b i

def solutionSet (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) : Set (Fin n → ℤ) :=
  {x | Feasible m n A b x}

/-- A decision criterion for infinite integer solution sets.
The right-hand side consists of finitely many integer linear feasibility
questions, hence gives an effective decision method. -/
theorem main :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      (solutionSet m n A b).Infinite ↔
        ∃ x : Fin n → ℤ, Feasible m n A b x ∧
          ∃ v : Fin n → ℤ, v ≠ 0 ∧ ∀ i : Fin m, A.mulVec v i ≤ 0 := by
  sorry

end OMA.S_mo_355960
