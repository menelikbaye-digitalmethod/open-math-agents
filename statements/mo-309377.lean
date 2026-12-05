import Mathlib

/-! # The determinant curvature
https://mathoverflow.net/questions/309377

We test the proposed 2-form pointwise on a surface in an orthonormal tangent frame. With Gaussian curvature K, the surface curvature operator sends z to K (⟪y,z⟫ x - ⟪x,z⟫ y), up to overall sign. In particular K=1 is realized by the round unit sphere. The proposed definition must work in this dimension (n=1) for the functional to exist in general. -/
namespace OMA.S_mo_309377

abbrev V := Fin 2 → ℝ

def surfaceCurvature (K : ℝ) (x y : V) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => K * (x i * y j - y i * x j)

theorem main : ∀ K : ℝ, K ≠ 0 → ¬ ∃ D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
    (∀ x, D x x = 0) ∧ ∀ x y, D x y = (surfaceCurvature K x y).det := by sorry
end OMA.S_mo_309377
