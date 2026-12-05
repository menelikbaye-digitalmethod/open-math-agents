import Mathlib
/-! Growth/Decay of conformal Killing fields in cone metrics.
https://mathoverflow.net/questions/466926 -/
noncomputable section
namespace OMA.S_mo_466926
open Filter Real
open scoped Topology InnerProductSpace
abbrev E := EuclideanSpace ℝ (Fin 3)
/-- Polar coordinates on the cone over the round sphere of radius 1/2:
`r = √‖y‖`, `p = y / (2‖y‖)`. The link metric is the induced Euclidean metric. -/
def radial (y u : E) : ℝ := ⟪‖y‖⁻¹ • y, u⟫_ℝ
def angular (y u : E) : E := (2 * ‖y‖)⁻¹ • (u - radial y u • (‖y‖⁻¹ • y))
/-- `dr² + r² γ`, with the radial and angular differentials written in the
exterior Euclidean coordinates `y = 2 r² p`. -/
def cone (y u v : E) : ℝ :=
  (radial y u / (2 * √‖y‖)) * (radial y v / (2 * √‖y‖)) +
    ‖y‖ * ⟪angular y u, angular y v⟫_ℝ
/-- Gaussian curvature of the link by Gauss's equation, the determinant of the
shape operator in an orthonormal tangent frame. The outward unit normal on the
radius-1/2 sphere is `p ↦ 2 • p`. -/
def linkCurvature (p u v : E) : ℝ :=
  let N : E → E := fun z => (2 : ℝ) • z
  ⟪fderiv ℝ N p u, u⟫_ℝ * ⟪fderiv ℝ N p v, v⟫_ℝ -
    ⟪fderiv ℝ N p u, v⟫_ℝ * ⟪fderiv ℝ N p v, u⟫_ℝ
/-- An explicit positive-curvature round link admits a smooth nonzero conformal
Killing field on its exterior cone. The derivative identity is the coordinate
formula `L_X g = 2 σ g`; the last clause is uniform decay of the metric norm. -/
theorem main :
    (∀ p u v : E, ‖p‖ = 1 / 2 → ⟪p,u⟫_ℝ = 0 → ⟪p,v⟫_ℝ = 0 →
      ‖u‖ = 1 → ‖v‖ = 1 → ⟪u,v⟫_ℝ = 0 → 0 < linkCurvature p u v) ∧
    ∃ (X : E → E) (σ : E → ℝ), ContDiff ℝ ⊤ X ∧
      (∃ y, 1 ≤ ‖y‖ ∧ X y ≠ 0) ∧
      (∀ y u v, 1 ≤ ‖y‖ →
        HasDerivAt (fun t : ℝ => cone (y + t • X y) u v)
          (2 * σ y * cone y u v - cone y (fderiv ℝ X y u) v -
            cone y u (fderiv ℝ X y v)) 0) ∧
      Tendsto (fun y => √(cone y (X y) (X y))) (comap (fun y : E => ‖y‖) atTop) (𝓝 0) := by sorry
end OMA.S_mo_466926
