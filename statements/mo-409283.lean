import Mathlib
/-! # Parallelism defect
https://mathoverflow.net/questions/409283

Pointwise formulation. In the convention where the oriented infinitesimal
parallel-transport defect on `w` is `R u v w`, use the sectional curvature
of the plane spanned by `u,v`. The result only requires trilinearity of the
curvature operator, not its additional symmetries. -/
namespace OMA.S_mo_409283
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def sectional (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (u v : E) : ℝ :=
  inner ℝ (R u v v) u / (inner ℝ u u * inner ℝ v v - (inner ℝ u v)^2)

theorem main : ∀ (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (u v : E),
    LinearIndependent ℝ ![u,v] →
      (0 < sectional R u v ↔ 0 < inner ℝ (R u v v) u) ∧
      (sectional R u v < 0 ↔ inner ℝ (R u v v) u < 0) ∧
      sectional (-R) u v = -sectional R u v ∧ ‖(-R) u v v‖ = ‖R u v v‖ := by sorry
end OMA.S_mo_409283
