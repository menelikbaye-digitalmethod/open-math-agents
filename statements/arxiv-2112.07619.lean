import Mathlib

/-!
# The transition matrix of the candidate maximum-entropy braid has Perron root φ + √φ

Source: https://arxiv.org/abs/2112.07619, Section VIII, Eqs. (13)-(14) (Spencer Ambrose Smith and
Sierra Dunn, "Topological Entropy of Surface Braids and Maximally Efficient Mixing")

For the candidate braid σ₁σ₃σ₂σ₄ on the two-point square lattice torus model, the paper gives the
4 × 4 integer transition matrix of Eq. (13), acting on a minimal generating set of intersection
coordinates. It states that this matrix has characteristic polynomial
λ⁴ - 2λ³ - 2λ² - 2λ + 1 and that the largest root of this polynomial is φ + √φ, where
φ = (1 + √5)/2 is the golden ratio (Eq. (14)); the topological entropy per operation of the braid
is then log(φ + √φ).

Modelling notes. The matrix is taken over ℤ exactly as printed and `Matrix.charpoly` is its
characteristic polynomial in ℤ[X]. The statement that φ + √φ is the largest root is given in the
strong form: it is a root, and every complex root has modulus at most φ + √φ, so that φ + √φ is
the spectral radius (Perron root) of the matrix. Only this computation is formalized. The paper's
conjecture (Eq. (15)), that log(φ + √φ) is the maximum topological entropy per operation over all
braids on planar lattice graphs, is open and is not what is stated here.
-/

namespace OMA.S_arxiv_2112_07619

open Polynomial

/-- The transition matrix of Eq. (13). -/
def A : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0; 0, 0, 0, 1; 0, 1, 1, 1; 1, 1, 2, 1]

/-- The golden ratio φ = (1 + √5)/2. -/
noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

/-- The claimed largest root φ + √φ of Eq. (14). -/
noncomputable def lam : ℝ := φ + Real.sqrt φ

theorem main :
    A.charpoly = X ^ 4 - 2 * X ^ 3 - 2 * X ^ 2 - 2 * X + 1 ∧
    lam ^ 4 - 2 * lam ^ 3 - 2 * lam ^ 2 - 2 * lam + 1 = 0 ∧
    ∀ z : ℂ, z ^ 4 - 2 * z ^ 3 - 2 * z ^ 2 - 2 * z + 1 = 0 → ‖z‖ ≤ lam := by
  sorry

end OMA.S_arxiv_2112_07619
