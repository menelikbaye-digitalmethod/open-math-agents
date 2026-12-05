import Mathlib

/-! Source: https://mathoverflow.net/questions/222532
Formalization credit: @brownjasonlee. Fix the target subspace by conditioning
on the independent second frame and rotating coordinates. The sampling law is a right-invariant probability measure on the orthogonal group.
The proof derives the normalized surface law of each rotated direction. The smallest singular value is tested by its variational
characterization on the full unit sphere of the k-dimensional domain.
The two tail factors retain both the target dimension and codimension. -/
namespace OMA.S_mo_222532
open Set Metric MeasureTheory Real
open scoped ENNReal
noncomputable section
abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin k)
abbrev UnitS (k : ℕ) := sphere (0 : Space k) 1
def surface (d : ℕ) : Measure (UnitS d) := (volume : Measure (Space d)).toSphere
def point {k d : ℕ} (U : Space k →ₗᵢ[ℝ] Space d) (u : UnitS k) : UnitS d :=
  ⟨U u, mem_sphere_zero_iff_norm.mpr ((U.norm_map _).trans (mem_sphere_zero_iff_norm.mp u.property))⟩
def tailFactor (m c : ℕ) (p q : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (sqrt (p/q)^m * sqrt ((1-p)/(1-q))^c))⁻¹

abbrev Rot (d : ℕ) := Space d ≃ₗᵢ[ℝ] Space d

theorem main : ∀ (k d : ℕ) (V : Submodule ℝ (Space d)) [MeasurableSpace (Rot d)]
    [MeasurableMul (Rot d)] (P : Measure (Rot d)) [IsProbabilityMeasure P] [P.IsMulRightInvariant]
    (U : Space k →ₗᵢ[ℝ] Space d), 0 < k → k ≤ Module.finrank ℝ V →
    Measurable (fun z : Rot d × UnitS d => point z.1.toLinearIsometry z.2) →
    ∀ p lo hi δ : ℝ, 0 < lo → lo < p → p < hi → hi < 1 → 0 < δ → δ < 1 →
    P {R | ∃ u : UnitS k, ‖V.starProjection (R (U (u:Space k)))‖ <
      sqrt lo - δ * sqrt hi / (1-δ)} ≤
      ENNReal.ofReal ((1+2/δ)^k) * (tailFactor (Module.finrank ℝ V) (Module.finrank ℝ Vᗮ) p lo +
        tailFactor (Module.finrank ℝ V) (Module.finrank ℝ Vᗮ) p hi) := by sorry
end
end OMA.S_mo_222532
