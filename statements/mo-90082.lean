import Mathlib
/-! # Errata for the Treatise of Analysis of Dieudonné
https://mathoverflow.net/questions/90082

The oscillation-event conclusion of the proposed martingale argument.
-/
namespace OMA.S_mo_90082
open MeasureTheory

def oscillations {X : Type*} (f : ℕ → X → ℝ) (a b : ℝ) : Set X :=
  {x | (∀ n, ∃ r ≥ n, b ≤ f r x) ∧ (∀ n, ∃ r ≥ n, f r x ≤ a)}

theorem main : ∀ {X : Type*} [m : MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ m) (f : ℕ → X → ℝ), Martingale f ℱ μ →
    (∀ n, 0 ≤ᵐ[μ] f n) → ∀ a b : ℝ, a < b → μ (oscillations f a b) = 0 := by sorry
end OMA.S_mo_90082
