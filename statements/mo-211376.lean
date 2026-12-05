import Mathlib.Geometry.Euclidean.Incenter
import Mathlib.Analysis.Normed.Affine.Simplex
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Measure-minimizing simplex with fixed inradius

The edited question asks whether a regular simplex attains the minimum for every
rotation-invariant positive Borel measure. Both inspheres are centered at the
origin, and the two simplices have the same inradius. The comparison includes
the boundary, since a general measure need not give the boundary measure zero.

Source: https://mathoverflow.net/questions/211376
Credit: @brennanmceachran
-/

namespace OMA.S_mo_211376

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Every rotation fixing the origin preserves the measure. -/
def RotationInvariant {n : ℕ} (μ : MeasureTheory.Measure (Space n)) : Prop :=
  ∀ U : Space n ≃ₗᵢ[ℝ] Space n, LinearMap.det U.toLinearEquiv.toLinearMap = 1 →
    MeasureTheory.Measure.map U μ = μ

theorem main : ∀ (n : ℕ) [NeZero n] (μ : MeasureTheory.Measure (Space n))
    (regular other : Affine.Simplex ℝ (Space n) n),
    RotationInvariant μ → regular.Equilateral → regular.incenter = 0 → other.incenter = 0 →
    regular.inradius = other.inradius → μ regular.closedInterior ≤ μ other.closedInterior := by
  sorry

end OMA.S_mo_211376
