import Mathlib

/-! # How big may the maximum set of entire function be?
https://mathoverflow.net/questions/290345

The entire distinguished boundary can be the maximum set, simultaneously at every radius. -/
namespace OMA.S_mo_290345

def skeleton (n : ℕ) (r : ℝ) : Set (Fin n → ℂ) := {z | ∀ i, ‖z i‖ = r}

def maximumSet {n : ℕ} (f : (Fin n → ℂ) → ℂ) (r : ℝ) : Set (Fin n → ℂ) :=
  {z | z ∈ skeleton n r ∧ ∀ w, (∀ i, ‖w i‖ ≤ r) → ‖f w‖ ≤ ‖f z‖}

theorem main : ∀ n : ℕ, 0 < n → ∃ f : (Fin n → ℂ) → ℂ,
    Differentiable ℂ f ∧ (∃ a b, f a ≠ f b) ∧
    ∀ r : ℝ, 0 ≤ r → maximumSet f r = skeleton n r := by sorry

end OMA.S_mo_290345
