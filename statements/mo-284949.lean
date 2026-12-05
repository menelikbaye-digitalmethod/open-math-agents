import Mathlib

/-!
# Are Pointwise conditions studied?, do they make sense?, do they have any applications?

Source: https://mathoverflow.net/questions/284949
Credit: @marcusbuffett
-/

namespace OMA.S_mo_284949

open scoped BigOperators

open MeasureTheory

/-- Finitely many interior values do not constrain an almost-everywhere
equivalence class of weak solutions. They are intrinsic when the solutions
are required to have continuous representatives. -/
theorem main : ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (hΩ : IsOpen Ω),
    (∀ (p : Finset (EuclideanSpace ℝ (Fin (n + 1)))) (_ : (↑p : Set _) ⊆ Ω)
      (u d : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (_ : Measurable u),
      ∃ v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
        Measurable v ∧ v =ᵐ[volume.restrict Ω] u ∧ Set.EqOn v d ↑p) ∧
    (∀ u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContinuousOn u Ω → ContinuousOn v Ω → u =ᵐ[volume.restrict Ω] v → Set.EqOn u v Ω) := by sorry

end OMA.S_mo_284949
