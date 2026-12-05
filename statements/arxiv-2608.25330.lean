import Mathlib

/-!
# Hessian determinant of the power of a parabolic defining function

Yalin Sun, Cheng Xing and Ruiwei Xu,
*New non-quadratic Euclidean complete affine maximal type hypersurfaces via Calabi affine geometry*,
Equation (2.1) in the proof of Theorem 1.2.
https://arxiv.org/abs/2608.25330

The first coordinate is indexed by `Unit` and the remaining coordinates by `Fin d`.
The matrix uses the displayed entries of the Hessian of the power of the defining
function. Its determinant is the formula in (2.1) with dimension `d + 1`.
-/

namespace OMA.S_arxiv_2608_25330

open Matrix

noncomputable def parabolicHeight {d : ℕ} (x₁ : ℝ) (x : Fin d → ℝ) : ℝ :=
  x₁ - ∑ i, (x i)^2 / 2

noncomputable def hessianEntries {d : ℕ} (β g : ℝ) (x : Fin d → ℝ) :
    Matrix (Unit ⊕ Fin d) (Unit ⊕ Fin d) ℝ :=
  (β * g ^ (β - 2)) •
    fromBlocks (of fun _ _ => β - 1)
      (of fun _ j => -(β - 1) * x j)
      (of fun i _ => -(β - 1) * x i)
      (of fun i j => (β - 1) * x i * x j - g * (1 : Matrix (Fin d) (Fin d) ℝ) i j)

theorem main : ∀ (d : ℕ) (_hd : 0 < d) (β x₁ : ℝ) (x : Fin d → ℝ)
    (hg : 0 < parabolicHeight x₁ x),
    (hessianEntries β (parabolicHeight x₁ x) x).det =
      (-1 : ℝ)^d * (β - 1) * β^(d + 1) *
        (parabolicHeight x₁ x) ^ (((d : ℝ) + 1) * β - ((d : ℝ) + 1) - 1) := by
  sorry

end OMA.S_arxiv_2608_25330
