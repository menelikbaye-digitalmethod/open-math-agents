import Mathlib

/-! # Inverse Function Theorem on Zygmund Spaces, is the inverse in the same Zygmund Space?
https://mathoverflow.net/questions/179339
-/

namespace OMA.S_mo_179339

def ZygmundOne (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f s ∧ (∃ M : ℝ, ∀ x ∈ s, |f x| ≤ M) ∧
    ∃ C : ℝ, ∀ x h : ℝ, x ∈ s → x + h ∈ s → x - h ∈ s → h ≠ 0 →
      |f (x + h) - 2 * f x + f (x - h)| ≤ C * |h|

theorem main :
    ∀ (s t : Set ℝ) (f g : ℝ → ℝ), IsOpen s → IsOpen t →
      Set.MapsTo f s t → Set.MapsTo g t s →
      Set.LeftInvOn g f s → Set.LeftInvOn f g t →
      ContDiffOn ℝ 1 f s → (∀ x ∈ s, deriv f x ≠ 0) →
      ZygmundOne s f → ZygmundOne t g := by
  sorry

end OMA.S_mo_179339
