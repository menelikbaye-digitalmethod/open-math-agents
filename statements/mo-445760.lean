import Mathlib
/-! # Changing coordinate to smoothen a function
https://mathoverflow.net/questions/445760 -/
namespace OMA.S_mo_445760
open scoped ContDiff NNReal
abbrev P := EuclideanSpace ℝ (Fin 2)
def Smoothable (U : Set P) (f : P → ℝ) : Prop :=
  ∃ V : Set P, ∃ φ ψ : P → P, IsOpen V ∧ (0 : P) ∈ V ∧
    Set.MapsTo φ V U ∧ Set.MapsTo ψ U V ∧ Set.LeftInvOn ψ φ V ∧ Set.RightInvOn ψ φ U ∧ φ 0 = 0 ∧
    ContinuousOn φ V ∧ ContinuousOn ψ U ∧
    ContDiffOn ℝ ∞ φ (V \ {0}) ∧ ContDiffOn ℝ ∞ ψ (U \ {0}) ∧ ContDiffOn ℝ ∞ (f ∘ φ) V

theorem main : ∀ (U : Set P) (f : P → ℝ), IsOpen U → (0 : P) ∈ U →
    ContinuousOn f U → ContDiffOn ℝ ∞ f (U \ {0}) →
    ((∃ H : ℝ → ℝ, ContDiffAt ℝ ∞ H 0 ∧ ∀ᶠ x in nhds (0 : P), f x = H ‖x‖) → Smoothable U f) ∧
    (Smoothable U f → ∃ γ : ℝ → P, ∃ a > (0 : ℝ), γ 0 = 0 ∧ ContinuousAt γ 0 ∧
      Set.InjOn γ (Set.Icc (-a) a) ∧ Set.MapsTo γ (Set.Icc (-a) a) U ∧
      ContDiffOn ℝ ∞ γ (Set.Ioo (-a) a \ {0}) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (f ∘ γ) (Set.Icc (-a) a)) := by sorry
end OMA.S_mo_445760
