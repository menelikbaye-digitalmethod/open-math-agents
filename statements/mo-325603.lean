import Mathlib

/-! Source: https://mathoverflow.net/questions/325603 -/

open MeasureTheory

namespace OMA.S_mo_325603

def signValue (b : Bool) : ℝ := if b then 1 else -1

def signProducts (ι κ : Type) : Set (ι × κ → ℝ) :=
  Set.range fun ab : (ι → Bool) × (κ → Bool) =>
    fun ij => signValue (ab.1 ij.1) * signValue (ab.2 ij.2)

/-- Local correlation matrices are exactly the points of the convex hull
of the finitely many outer products of sign vectors. Thus membership can
be tested by linear feasibility in the convex combination weights. -/
theorem main : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (C : ι × κ → ℝ),
    (∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ j, Measurable (Y j)) ∧
      (∀ i ω, |X i ω| ≤ 1) ∧ (∀ j ω, |Y j ω| ≤ 1) ∧
      ∀ i j, C (i, j) = ∫ ω, X i ω * Y j ω ∂μ) ↔
    C ∈ convexHull ℝ (signProducts ι κ) := by sorry

end OMA.S_mo_325603
