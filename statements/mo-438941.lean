import Mathlib

/-
Source: https://mathoverflow.net/questions/438941
Credit: @joaonevess

Let u be a smooth function defined on the unit sphere S². Does there exist
a plane P passing through the origin such that P ∩ S² contains at least
three points x₁, x₂, x₃ with ∇u(xᵢ) · n = 0, i = 1, 2, 3, where n is a
vector normal to the plane P?

The posted answer treats critical points of the restriction to the great
circle. The direction asked about is the normal to its plane. The
counterexample here is the restriction of
x₀ + x₁ + x₂ + x₁² + 2 x₂² to the unit sphere.

S² is the unit sphere in Euclidean three-space with its usual smooth
manifold structure. The three points must be distinct. A plane through
the origin is represented by its unit normal n, and its points x satisfy
⟨n, x⟩ = 0. Normalizing a nonzero normal preserves the zero condition.
For x in that plane, n is tangent to S² at x. The derivative of u along
t ↦ cos(t)x + sin(t)n at t = 0 is therefore ∇u(x) · n, with the intrinsic
gradient for the metric induced from Euclidean space. The observation
about two points explains the question about three. There are no
numerical data to check.
-/

open Metric Set Module
open scoped Manifold ContDiff RealInnerProductSpace EuclideanSpace

namespace OMA.S_mo_438941

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev S2 := sphere (0 : Ambient) 1

noncomputable def normalCurve (x n : S2) (h : ⟪(n : Ambient), (x : Ambient)⟫ = 0)
    (t : ℝ) : S2 :=
  ⟨Real.cos t • (x : Ambient) + Real.sin t • (n : Ambient), by
    have hx : ‖(x : Ambient)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    have hn : ‖(n : Ambient)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using n.property
    rw [Metric.mem_sphere, dist_zero_right]
    have hs : ‖Real.cos t • (x : Ambient) + Real.sin t • (n : Ambient)‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, hx, hn,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm (n : Ambient) (x : Ambient), h]
      simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq t]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by simpa using hs)⟩

noncomputable def normalDerivative (u : S2 → ℝ) (x n : S2)
    (h : ⟪(n : Ambient), (x : Ambient)⟫ = 0) : ℝ :=
  deriv (fun t => u (normalCurve x n h t)) 0

theorem main :
    ∀ u : S2 → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u →
      ∃ n x₁ x₂ x₃ : S2, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        ∃ (h₁ : ⟪(n : Ambient), (x₁ : Ambient)⟫ = 0)
          (h₂ : ⟪(n : Ambient), (x₂ : Ambient)⟫ = 0)
          (h₃ : ⟪(n : Ambient), (x₃ : Ambient)⟫ = 0),
          normalDerivative u x₁ n h₁ = 0 ∧ normalDerivative u x₂ n h₂ = 0 ∧
            normalDerivative u x₃ n h₃ = 0 := by
  sorry

end OMA.S_mo_438941
