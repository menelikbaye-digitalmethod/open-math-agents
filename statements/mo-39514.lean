import Mathlib

/-!
# The determinant of the relaxation iteration matrix

Source: https://mathoverflow.net/questions/39514
Credit: @zarnab222-dev

The question splits a square matrix as A = D - E - F (D the diagonal, -E the strictly lower and
-F the strictly upper triangular part) and considers the relaxation iteration matrix
L_omega = (D - omega E)^(-1) ((1 - omega) D + omega F) for complex omega. It states: Because of
the formula det L_omega = (1 - omega)^n, a necessary condition for the convergence of the
relaxation method is that omega is in D(1;1) (the open disk of radius 1 centred at 1), where
convergence means spectral radius of L_omega below 1. This file states both: for every complex
n x n matrix A with nonzero diagonal entries (so that D - omega E is invertible), the formula
det L_omega = (1 - omega)^n holds, and, when n >= 1, if every eigenvalue of L_omega (root of its
characteristic polynomial) has modulus < 1, then |omega - 1| < 1.
-/

namespace OMA.S_mo_39514

/-- The diagonal part `D` of `A`. -/
def Dm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => A i i

/-- `E`: minus the strictly lower triangular part of `A`. -/
def Em {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if j < i then -A i j else 0

/-- `F`: minus the strictly upper triangular part of `A`. -/
def Fm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i < j then -A i j else 0

/-- The relaxation iteration matrix `L_ω`. -/
noncomputable def Lrel {n : ℕ} (ω : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Dm A - ω • Em A)⁻¹ * ((1 - ω) • Dm A + ω • Fm A)

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (ω : ℂ), (∀ i, A i i ≠ 0) →
    (Lrel ω A).det = (1 - ω) ^ n ∧
      (1 ≤ n → (∀ μ ∈ (Lrel ω A).charpoly.roots, ‖μ‖ < 1) → ‖ω - 1‖ < 1) := by
  sorry

end OMA.S_mo_39514
