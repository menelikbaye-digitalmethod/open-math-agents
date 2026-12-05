import Mathlib

/-!
In the square subcase (required to add the displayed matrices without further changes), an unrestricted deterministic shift can force every singular value to escape. We record a dimension-independent bound on every unit direction, and the quantitative Markov factor for the unscaled independent Gaussian product-plus-noise model.
Source: https://mathoverflow.net/questions/384720
-/
namespace OMA.S_mo_384720
noncomputable section
open MeasureTheory
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main : (∀ (n : ℕ) (B : E n →L[ℝ] E n) (c : ℝ), 0 ≤ c → ∀ v : E n, ‖v‖=1 →
    c-‖B‖ ≤ ‖c • v + B v‖) ∧
    (∀ n : ℕ, 0<n →
      (4*((n:ℝ)^3+(n:ℝ)^2))/((n:ℝ)^3)^2 ≤ 8/(n:ℝ)^3) ∧
    (∀ (n : ℕ) (B : E n →L[ℝ] E n) (c : ℝ), 0 ≤ c → ‖B‖ ≤ c/2 →
      ∀ v : E n, ‖v‖=1 → c/2 ≤ ‖c • v + B v‖) := by
  sorry

end
end OMA.S_mo_384720
