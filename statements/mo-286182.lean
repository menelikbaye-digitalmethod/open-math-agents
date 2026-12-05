import Mathlib

/-!
# Justification for using polar coordinate with Riemannian metric
Source: https://mathoverflow.net/questions/286182

Work in the given normal coordinate chart, so `G x` is the metric tensor
in Cartesian normal coordinates and the inner-product hypothesis is the
metric conclusion of Theorem 1.4.4 quoted in the question. `ω` represents
the local angular parametrization; only its derivative and its unit value
at the angle in question are needed. The metric at `r = 0` in polar notation
means the pullback under the smooth parametrization, *not* the coefficients
in an invertible chart there. The bilinear identity gives all components,
including rr = 1, r-angular = 0 and angular-angular = 0.
-/
namespace OMA.S_mo_286182
noncomputable section
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def polar {n : ℕ} (ω : E n → E (n+1)) (p : ℝ × E n) := p.1 • ω p.2
def polarMetric {n : ℕ} (G : E (n+1) → E (n+1) →L[ℝ] E (n+1) →L[ℝ] ℝ)
    (ω : E n → E (n+1)) (p u v : ℝ × E n) :=
  G (polar ω p) (fderiv ℝ (polar ω) p u) (fderiv ℝ (polar ω) p v)
open Filter Topology

theorem main : ∀ (n : ℕ) (_ : 0 < n)
    (G : E (n+1) → E (n+1) →L[ℝ] E (n+1) →L[ℝ] ℝ)
    (_ : ContinuousAt G 0) (_ : ∀ x y, G 0 x y = inner ℝ x y)
    (ω : E n → E (n+1)) (a : E n) (_ : ContDiffAt ℝ 1 ω a)
    (_ : ‖ω a‖ = 1) (u v : ℝ × E n),
    polarMetric G ω (0,a) u v = u.1 * v.1 ∧
    Tendsto (fun r : ℝ => polarMetric G ω (r,a) u v) (𝓝 0) (𝓝 (u.1 * v.1)) := by sorry
end
end OMA.S_mo_286182
