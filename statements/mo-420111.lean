import Mathlib

/-! # Hodge theory in higher eigen-spaces?
Source: https://mathoverflow.net/questions/420111

On total sections of a Hodge complex, `d` is the differential and `δ` is
its codifferential. Only their square-zero identities are needed here. -/
namespace OMA.S_mo_420111

theorem main :
    ∀ {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
      (d δ : Module.End 𝕜 V),
      (∀ x, d (d x) = 0) → (∀ x, δ (δ x) = 0) →
      ∀ (μ : 𝕜), μ ≠ 0 →
      let E := Module.End.eigenspace (d * δ + δ * d) μ
      (∀ x ∈ E, d x ∈ E) ∧
      (∀ x ∈ E, μ⁻¹ • δ x ∈ E) ∧
      (∀ x ∈ E, d (μ⁻¹ • δ x) + μ⁻¹ • δ (d x) = x) ∧
      (∀ x ∈ E, d x = 0 ↔ ∃ y ∈ E, d y = x) := by sorry

end OMA.S_mo_420111
