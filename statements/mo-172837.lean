import Mathlib

/-!
# A cofactor of a path Laplacian with a diagonal perturbation

For a three-vertex path with edge weights a and b, perturb its Laplacian by
(diag d₁ d₂ d₃). The (0,0) cofactor is the stated polynomial. Setting a=b=1
gives a concrete unweighted example of the cofactor asked about in the question.

Source: https://mathoverflow.net/questions/172837
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_172837

def perturbedPath (a b d₁ d₂ d₃ : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![a+d₁, -a, 0], ![-a, a+b+d₂, -b], ![0, -b, b+d₃]]

theorem main : ∀ a b d₁ d₂ d₃ : ℚ,
    Matrix.det ((perturbedPath a b d₁ d₂ d₃).submatrix ![1, 2] ![1, 2]) =
      a*b + a*d₃ + b*d₂ + b*d₃ + d₂*d₃ := by sorry

end OMA.S_mo_172837