import Mathlib

/-!
# A real invertible matrix whose quadratic system has no solution with two non-zero components

Source: https://arxiv.org/abs/2512.12418, Remark 2.2 (Xabier García-Martínez and
Andrés Pérez-Rodríguez, "A note on complete evolution algebras")

For a square matrix A the paper studies the polynomial system (2.1): x_i ^ 2 = (A x)_i for all i.
Theorem 2.1 of the paper shows that for a complex invertible A this system always has a solution
with at least two non-zero components. Remark 2.2 observes that this fails over the real numbers:
for the real matrix A with rows (1, -2, -3), (0, 0, 1), (0, 1, 1) the only non-trivial real
solution of the system is (1, 0, 0), which has a single non-zero component.

This file formalizes Remark 2.2 (which the paper justifies by a computer-assisted calculation):
the matrix A is invertible (its determinant is non-zero), and a real vector x solves the system
exactly when x is the trivial solution 0 or x = (1, 0, 0). In particular no real solution has two
or more non-zero components. Theorem 2.1 itself and the conjectures discussed in the paper are
not what is stated here.
-/

namespace OMA.S_arxiv_2512_12418

/-- The real matrix of Remark 2.2. -/
def A : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, -3; 0, 0, 1; 0, 1, 1]

/-- `x` solves the system (2.1) of the paper for the matrix `M`: `x i ^ 2 = (M x) i` for all `i`. -/
def IsSolution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, x i ^ 2 = (M.mulVec x) i

theorem main : A.det ≠ 0 ∧ ∀ x : Fin 3 → ℝ, IsSolution A x ↔ (x = 0 ∨ x = ![1, 0, 0]) := by
  sorry

end OMA.S_arxiv_2512_12418
