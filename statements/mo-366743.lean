import Mathlib
/-! # Image restoration quality general lower bounds
Source: https://mathoverflow.net/questions/366743 -/
open MeasureTheory
open scoped ENNReal BigOperators
namespace OMA.S_mo_366743
/-- Images on a finite periodic pixel grid with Euclidean norm. -/
abbrev Image (G : Type*) [Fintype G] := EuclideanSpace ℝ G
/-- Circular convolution. -/
noncomputable def blur {G : Type*} [Fintype G] [AddCommGroup G] (h f : Image G) : Image G :=
  WithLp.toLp 2 (fun p => ∑ q : G, f q * h (p - q))
/-- Additive noise observation law. -/
noncomputable def obs {G : Type*} [Fintype G] [AddCommGroup G] (h : Image G)
    (μ : Measure (Image G)) (f : Image G) : Measure (Image G) :=
  μ.map (fun n => blur h f + n)
/-- Worst expected Euclidean reconstruction error. -/
noncomputable def risk {G : Type*} [Fintype G] [AddCommGroup G] (h : Image G)
    (μ : Measure (Image G)) (S : Set (Image G)) (T : Image G → Image G) : ℝ≥0∞ :=
  ⨆ f : S, ∫⁻ y, edist (T y) f.1 ∂(obs h μ f.1)
/-- A two-image overlap lower bound, valid for every measurable estimator, and infinite
worst-case error when the image class contains an entire nonzero nullspace line. -/
theorem main :
    ∀ {G : Type} [Fintype G] [AddCommGroup G] (h : Image G)
      (μ : Measure (Image G)) [IsProbabilityMeasure μ]
      (S : Set (Image G)) (T : Image G → Image G), Measurable T →
      (∀ f ∈ S, ∀ g ∈ S, ∀ (ρ : Measure (Image G)) (p q : Image G → ℝ≥0∞),
        Measurable p → Measurable q →
        obs h μ f = ρ.withDensity p → obs h μ g = ρ.withDensity q →
        edist f g * (∫⁻ y, min (p y) (q y) ∂ρ) ≤ 2 * risk h μ S T) ∧
      ((∃ v : Image G, v ≠ 0 ∧ blur h v = 0 ∧ ∀ a : ℝ, a • v ∈ S) →
        risk h μ S T = ∞) := by sorry
end OMA.S_mo_366743
