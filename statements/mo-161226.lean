import Mathlib

/-! # Noncommutative Poincaré inequalities

https://mathoverflow.net/questions/161226

A context valid for all finite trace exponents, without finite dimensionality:
a faithful tracial state on a unital C*-algebra, and the derivation given by
a fixed noncentral orthogonal projection. Its image is the off-diagonal
subspace relative to the projection.
-/
namespace OMA.S_mo_161226
open scoped ComplexOrder

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def lpNorm (τ : B →ₚ[ℂ] ℂ) (p : ℝ) (x : B) : ℝ :=
  (τ (CFC.rpow (star x * x) (p / 2))).re ^ (1 / p)

noncomputable def comm (F : B) : B →ₗ[ℂ] B := LinearMap.mulRight ℂ F - LinearMap.mulLeft ℂ F

theorem main : ∀ (τ : B →ₚ[ℂ] ℂ), τ 1 = 1 → (∀ x y : B, τ (x*y) = τ (y*x)) →
    (∀ x : B, τ (star x * x) = 0 → x = 0) → ∀ (F : B), IsStarProjection F →
    (∃ y : B, y * F ≠ F * y) →
    IsCompl (comm F).ker (comm F).range ∧
    ∀ (p : ℝ), 1 ≤ p → ∀ x ∈ (comm F).range,
      lpNorm τ p x ≤ lpNorm τ p (x * F - F * x) := by sorry
end OMA.S_mo_161226
