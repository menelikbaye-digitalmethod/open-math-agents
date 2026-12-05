import Mathlib

open MeasureTheory
open scoped ContDiff

namespace OMA.S_arxiv_2011_07244

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def width (K : Set Plane) (u : Plane) : ℝ :=
  sSup ((fun x => inner ℝ u x) '' K) - sInf ((fun x => inner ℝ u x) '' K)

def IsUnitWidthBody (K : Set Plane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ ∀ u : Plane, ‖u‖ = 1 → width K u = 1

def reuleaux (v : Fin 3 → Plane) : Set Plane :=
  ⋂ i, Metric.closedBall (v i) 1

noncomputable def firstEigenvalue (K : Set Plane) (p : ℝ) : ℝ :=
  sInf {q | ∃ f : Plane → ℝ, f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧
    q = (∫ x, Real.rpow ‖fderiv ℝ f x‖ p) / (∫ x, Real.rpow |f x| p)}

noncomputable def inradius (K : Set Plane) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ x : Plane, Metric.closedBall x r ⊆ K}

/-- The conjecture of Section 5 of https://arxiv.org/abs/2011.07244. -/
theorem main :
    ∀ v : Fin 3 → Plane, (∀ i j, i ≠ j → dist (v i) (v j) = 1) →
      ∀ K : Set Plane, IsUnitWidthBody K →
        (∀ p : ℝ, 1 ≤ p → firstEigenvalue K p ≤ firstEigenvalue (reuleaux v) p) ∧
        (inradius K)⁻¹ ≤ (inradius (reuleaux v))⁻¹ := by
  sorry

end OMA.S_arxiv_2011_07244
