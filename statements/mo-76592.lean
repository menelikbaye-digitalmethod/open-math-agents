import Mathlib

/-!
# A lower bound for a finite exponential sum near the origin

For any finite family of real phases θᵢ, the modulus of Σ exp(iθᵢ) is at
least the number of terms minus Σ|θᵢ|. Applying this to θᵢ = ⟨w,vᵢ⟩ gives
an explicit lower bound near the origin for the truncated lattice kernel in
the question. The statement applies to any finite index set.

Source: https://mathoverflow.net/questions/76592
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_76592

theorem main : ∀ (α : Type) [DecidableEq α] (S : Finset α) (θ : α → ℝ),
    (S.card : ℝ) - ∑ i ∈ S, |θ i| ≤ ‖∑ i ∈ S, Complex.exp (Complex.I * θ i)‖ := by sorry

end OMA.S_mo_76592