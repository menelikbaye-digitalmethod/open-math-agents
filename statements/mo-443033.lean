import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive definiteness of a matrix-valued exponential kernel

Source: https://mathoverflow.net/questions/443033/positive-definiteness-of-a-matrix-valued-function
Question by tsnao (2023, CC BY-SA 4.0), cross-posted from
https://math.stackexchange.com/questions/4660807.

This is the proposed sufficient condition B + Bᵀ ≥ 0 in the question.
The exponential is the matrix exponential. Positive definiteness means
the nonnegative finite quadratic sums explicitly specified by the author,
not pointwise positive definiteness of the individual matrices.

On the diagonal the kernel is the identity, the common continuous extension
of both displayed off-diagonal formulas for α > 0.
-/

namespace OMA.S_mo_443033

noncomputable def kernel {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (α t s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  if t = s then 1
  else if s < t then NormedSpace.exp (-(|t - s| ^ α) • B)
  else NormedSpace.exp (-(|t - s| ^ α) • B.transpose)

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (B : Matrix (Fin d) (Fin d) ℝ) (α : ℝ),
      0 < α → α < 2 → (B + B.transpose).PosSemidef →
      ∀ (n : ℕ) (t : Fin n → ℝ) (x : Fin n → Fin d → ℝ),
        0 ≤ ∑ i, ∑ j, dotProduct (x i) ((kernel B α (t i) (t j)).mulVec (x j)) := by
  sorry

end OMA.S_mo_443033
