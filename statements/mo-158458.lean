import Mathlib
/-! # 3D objects with projections of constant area
https://mathoverflow.net/questions/158458

View an object in an arbitrary orthonormal frame, then drop the depth coordinate.
Lebesgue measure in the resulting Euclidean plane is the area of the shadow.
-/
namespace OMA.S_mo_158458
open scoped ENNReal
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def project (x : Space) : Plane := WithLp.toLp 2 (fun i => x i.castSucc)
theorem main : ∃ K : Set Space, IsCompact K ∧ (interior K).Nonempty ∧
    (∀ c r, K ≠ Metric.closedBall c r) ∧
    ∃ A : ℝ≥0∞, 0 < A ∧ A < ⊤ ∧ ∀ frame : Space ≃ₗᵢ[ℝ] Space,
      MeasureTheory.volume ((project ∘ frame) '' K) = A := by sorry
end OMA.S_mo_158458
