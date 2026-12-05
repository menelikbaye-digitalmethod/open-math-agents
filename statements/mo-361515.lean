import Mathlib

/-!
# Principle of condensation of singularities (quantifier swap in Banach spaces)

Source: https://mathoverflow.net/questions/361515
Credit: @thechendev-tech

If V is a Banach space over 𝕜 (ℝ or ℂ) and {φ_{i, j}}_{i, j ∈ ℕ} ⊆ V* is a doubly indexed
family of continuous linear functionals, then
  (∀ i, ∃ f_i ∈ V, sup_j ‖φ_{i, j} f_i‖ = ∞) ↔ (∃ f ∈ V, ∀ i, sup_j ‖φ_{i, j} f‖ = ∞),
where sup_j ‖φ_{i, j} f‖ = ∞ is expressed in ℝ≥0∞ as (⨆ j : ℕ, ENNReal.ofReal ‖φ i j f‖) = ⊤.
-/

namespace OMA.S_mo_361515

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (V : Type) [NormedAddCommGroup V] [NormedSpace 𝕜 V]
      [CompleteSpace V] (φ : ℕ → ℕ → (V →L[𝕜] 𝕜)),
      (∀ i : ℕ, ∃ f : V, (⨆ j : ℕ, ENNReal.ofReal ‖φ i j f‖) = ⊤) ↔
      (∃ f : V, ∀ i : ℕ, (⨆ j : ℕ, ENNReal.ofReal ‖φ i j f‖) = ⊤) := by
  sorry

end OMA.S_mo_361515
