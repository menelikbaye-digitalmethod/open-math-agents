import Mathlib

/-! Source: https://mathoverflow.net/questions/93897 -/

namespace OMA.S_mo_93897

open Filter Set MeasureTheory
open scoped Pointwise symmDiff Topology

def boundedMeasurable {G : Type*} [MeasurableSpace G] (f : G → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

/-- A left Følner sequence for a Haar measure gives a left invariant mean on bounded measurable functions, respecting almost-everywhere equality. -/
theorem main : ∀ (G : Type*) [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (S : ℕ → Set G),
    (∀ n, MeasurableSet (S n) ∧ 0 < μ (S n) ∧ μ (S n) < ⊤) →
    (∀ g : G, Tendsto (fun n => μ.real ((g • S n) ∆ S n) / μ.real (S n)) atTop (𝓝 0)) →
    ∃ mean : (G → ℝ) → ℝ,
      mean 1 = 1 ∧
      (∀ f g : G → ℝ, boundedMeasurable f → boundedMeasurable g →
        mean (f + g) = mean f + mean g) ∧
      (∀ (c : ℝ) (f : G → ℝ), boundedMeasurable f → mean (c • f) = c * mean f) ∧
      (∀ f : G → ℝ, boundedMeasurable f → (∀ x, 0 ≤ f x) → 0 ≤ mean f) ∧
      (∀ (g : G) (f : G → ℝ), boundedMeasurable f → mean (fun x => f (g * x)) = mean f) ∧
      (∀ f g : G → ℝ, boundedMeasurable f → boundedMeasurable g →
        f =ᵐ[μ] g → mean f = mean g) := by sorry

end OMA.S_mo_93897
