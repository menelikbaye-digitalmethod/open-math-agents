import Mathlib

/-!
# The first nonvanishing derivative at 0 of a 2 × 2 Gaussian kernel determinant

Title of the post: 'Behaviour of the Gaussian kernel matrix at small scales'.

Source: https://mathoverflow.net/questions/288295

The posing sentences, quoted from the post (TeX as posted):

'Let $x_1,x_2,\dots,x_p$ be distinct points in $\mathbb{R}^d$ in general position where $p \geq 2$. Let
$K(\lambda) = ( \exp(-\lambda\|x_i - x_j\|^2) )_{1\leq i,j \leq p}$ denote the Gaussian kernel matrix for
$x_i$'s with scale parameter $\lambda > 0$ and let $\Delta(\lambda) := \det K(\lambda)$.'

'What is the smallest value of $k$ for which $\Delta^{(k)}(0) \neq 0?$ We can see $k=1$ when $p=2$.'

Reading choices.
* The case p = 2, which the post answers ('We can see $k=1$ when $p=2$'), is formalized. The question for
  general p is not.
* The points are two distinct points x 0, x 1 of `EuclideanSpace ℝ (Fin d)`, for any d. For two distinct
  points 'general position' adds no condition.
* Δ is the determinant of the matrix with entries exp(-λ‖xᵢ - xⱼ‖²), as a function of every real λ. Its
  formula is analytic in λ, and Δ^(k)(0) is the k-th derivative of this function at 0 (`iteratedDeriv`).
* 'the smallest k with Δ^(k)(0) ≠ 0 is 1' is `IsLeast {k | iteratedDeriv k Δ 0 ≠ 0} 1`: Δ(0) = 0 and
  Δ'(0) ≠ 0.
* The post's second question (an exponent t with λ^t K(λ)⁻¹ converging to a nonzero limit as λ → 0⁺, where the
  post says t = 1 for p = 2) is not formalized here.

When this statement was written the page had no answers.
-/

namespace OMA.S_mo_288295

/-- The Gaussian kernel matrix of the points `x` at scale `l`. -/
noncomputable def gaussKernel {d p : ℕ} (x : Fin p → EuclideanSpace ℝ (Fin d)) (l : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => Real.exp (-(l * ‖x i - x j‖ ^ 2))

theorem main : ∀ (d : ℕ) (x : Fin 2 → EuclideanSpace ℝ (Fin d)), x 0 ≠ x 1 →
    IsLeast {k : ℕ | iteratedDeriv k (fun l : ℝ => (gaussKernel x l).det) 0 ≠ 0} 1 := by
  sorry

end OMA.S_mo_288295
