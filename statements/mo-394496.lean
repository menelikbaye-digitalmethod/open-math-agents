import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Maximum-volume submatrices of a Khatri–Rao product of matrix exponentials

Source: https://mathoverflow.net/questions/394496/maximum-volume-submatrices-of-a-khatri-rao-product-of-matrix-exponentials
Question by Jandré Snyman (2021, CC BY-SA 4.0).

Right stochastic means entrywise nonnegative with every row sum equal to
one. Each transition matrix is the genuine matrix exponential specified
in the source. The second exponential is denoted P₂, as in all subsequent
source formulas (the second Q₂ label in (*) is a typographical error).
An injective list of row pairs selects n distinct rows of
the columnwise Khatri–Rao product. Their order does not affect the absolute
determinant, so this formulation allows every order of the selected rows.
-/

namespace OMA.S_mo_394496

def RightStochastic {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ R i j) ∧ ∀ i, ∑ j, R i j = 1

noncomputable def transition {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (μ • (R - 1))

def selectedMatrix {n : ℕ} (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ)
    (rows : Fin n → Fin n × Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun k j => P₁ (rows k).1 j * P₂ (rows k).2 j

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ) (μ₁ μ₂ : ℝ),
      RightStochastic R₁ → RightStochastic R₂ → 0 < μ₁ → 0 < μ₂ →
      ∀ rows : Fin n → Fin n × Fin n, Function.Injective rows →
        |(selectedMatrix (transition R₁ μ₁) (transition R₂ μ₂) rows).det| ≤
          |(selectedMatrix (transition R₁ μ₁) (transition R₂ μ₂) (fun i => (i, i))).det| := by
  sorry

end OMA.S_mo_394496
