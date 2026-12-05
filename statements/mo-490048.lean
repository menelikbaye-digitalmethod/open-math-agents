import Mathlib

open MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace OMA.S_mo_490048

/-- Index positive dimensions by n + 1. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- At each boundary point a rigid coordinate chart makes the domain a local
strict subgraph of a Lipschitz function. -/
def HasLipschitzBoundary {n : ℕ} (Ω : Set (Space n)) : Prop :=
  ∀ y ∈ frontier Ω,
    ∃ (r : ℝ) (chart : AffineIsometryEquiv ℝ (Space n) (Space n))
      (L : ℝ≥0) (h : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < r ∧ LipschitzWith L h ∧
        ∀ x ∈ Metric.ball y r, x ∈ Ω ↔
          chart x (Fin.last n) < h (WithLp.toLp 2 fun i => chart x i.castSucc)

def IsSmoothTest {n : ℕ} (Ω : Set (Space n)) (φ : Space n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- The distributional gradient is represented by g if integration by parts
holds in each coordinate against all compactly supported smooth tests. -/
def HasWeakGradient {n : ℕ} (Ω : Set (Space n))
    (w : Space n → ℝ) (g : Space n → Space n) : Prop :=
  ∀ (i : Fin (n + 1)) (φ : Space n → ℝ), IsSmoothTest Ω φ →
    (∫ x in Ω, w x * fderiv ℝ φ x (PiLp.single 2 i 1)) =
      -(∫ x in Ω, g x i * φ x)

/-- MathOverflow 490048. Does every almost everywhere positive L^p function
on a bounded Lipschitz domain occur as the norm of a W^{1,p} gradient? -/
theorem main :
    ∀ (n : ℕ) (Ω : Set (Space n)),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → HasLipschitzBoundary Ω →
      ∀ (p : ℝ≥0∞) (v : Space n → ℝ), 1 < p → p < ⊤ →
        MemLp v p (volume.restrict Ω) → (∀ᵐ x ∂(volume.restrict Ω), 0 < v x) →
        ∃ (w : Space n → ℝ) (g : Space n → Space n),
          MemLp w p (volume.restrict Ω) ∧ MemLp g p (volume.restrict Ω) ∧
            HasWeakGradient Ω w g ∧ (∀ᵐ x ∂(volume.restrict Ω), ‖g x‖ = v x) := by
  sorry

end OMA.S_mo_490048
