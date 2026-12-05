import Mathlib

/-! Infinitesimal generator of a Markov process acting on a measure.
https://mathoverflow.net/questions/420234 -/
namespace OMA.S_mo_420234

open Filter MeasureTheory
open scoped Topology

def IsGeneratorValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ → E → E) (f g : E) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (P t f - f)) (𝓝[>] 0) (𝓝 g)

abbrev Tests := BoundedContinuousFunction ℝ ℝ

/-- The transition of the deterministic Markov process `x ↦ x + t`. -/
noncomputable def translation (t : ℝ) (f : Tests) : Tests :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => f (x + t), f.continuous.comp (continuous_id.add continuous_const)⟩
    (2 * ‖f‖) (by
      intro x y
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        simpa [two_mul] using add_le_add (f.norm_coe_le_norm (x+t)) (f.norm_coe_le_norm (y+t))))

theorem main :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (P : ℝ → E →L[ℝ] E) (D : Submodule ℝ E) (A : D →ₗ[ℝ] E),
      (∀ f : D, IsGeneratorValue (fun t => P t) f (A f)) →
      ∀ μ : E →L[ℝ] ℝ,
      ∃ L : D →ₗ[ℝ] ℝ,
        (∀ f, L f = μ (A f)) ∧
        (∀ f : D, Tendsto (fun t : ℝ => (μ (P t f) - μ f) / t) (𝓝[>] 0) (𝓝 (L f))) ∧
        (∀ f : D, ‖L f‖ ≤ ‖μ‖ * (‖(f : E)‖ + ‖A f‖))) ∧
    (∀ f g : Tests, IsGeneratorValue translation f g →
      Tendsto (fun t : ℝ => ((∫ x, f x ∂Measure.dirac t) -
        (∫ x, f x ∂Measure.dirac (0 : ℝ))) / t) (𝓝[>] 0) (𝓝 (g 0))) ∧
    ¬ ∃ (νp νm : Measure ℝ) (_ : IsFiniteMeasure νp) (_ : IsFiniteMeasure νm),
        ∀ f g : Tests, IsGeneratorValue translation f g →
          g 0 = (∫ x, f x ∂νp) - (∫ x, f x ∂νm) := by sorry

end OMA.S_mo_420234
