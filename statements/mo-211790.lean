import Mathlib

/-!
When A is the identity and the objective coefficients are nonnegative, the
optimization problem in the question has value minᵢ wᵢ. Every nonnegative
unit vector has objective at least that minimum, and the corresponding
coordinate vector attains it. This holds in every positive dimension.

Source: https://mathoverflow.net/questions/211790
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_211790

theorem main : ∀ (n : ℕ) (w : Fin n → ℝ) (m : ℝ) (i₀ : Fin n),
    0 ≤ m → w i₀ = m → (∀ i, m ≤ w i) →
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i ^ 2) = 1 → m ≤ ∑ i, w i * x i) ∧
    (∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i ^ 2) = 1 ∧ (∑ i, w i * x i) = m) := by sorry

end OMA.S_mo_211790