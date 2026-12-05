import Mathlib

/-! Conjecture 2.38, the fundamental inequality conjecture for Banach spaces,
in arXiv:2201.00125. For a finite family, tightness means that its frame
operator is a nonzero scalar multiple of the identity. -/
namespace OMA.S_arxiv_2201_00125
open scoped BigOperators

def balanced {n : ℕ} (d : ℕ) (v : Fin n → ℝ) (s : ℝ) : Prop :=
  ∀ i, (d:ℝ) * (v i)^s ≤ ∑ j, (v j)^s

theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E] (n d : ℕ),
    Module.finrank 𝕜 E = d → 0 < d → d ≤ n → ∀ a b c : Fin n → ℝ,
    (∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ 0 ≤ c i) →
    ((∃ (f : Fin n → E →L[𝕜] 𝕜) (v : Fin n → E) (c₀ : 𝕜), c₀ ≠ 0 ∧
      (∀ x : E, ∑ j, (f j x) • v j = c₀ • x) ∧
      ∀ j, ‖f j‖ = a j ∧ ‖v j‖ = b j ∧ ‖f j (v j)‖ = c j) ↔
      ∃ p q r : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧
        balanced d a p ∧ balanced d b q ∧ balanced d c r) := by sorry

end OMA.S_arxiv_2201_00125
