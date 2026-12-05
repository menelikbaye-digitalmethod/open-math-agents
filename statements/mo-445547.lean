import Mathlib

/-!
# Moment-curve sections in a trivial bundle

For distinct real parameters t₀,…,tₙ, the points (tᵢ,tᵢ²,…,tᵢⁿ)
in ℝⁿ are affinely independent. They therefore give n+1 constant sections
in general position for a trivial rank-n bundle. We formalize the standard
homogeneous-coordinate criterion: the vectors (1,tᵢ,…,tᵢⁿ) are linearly
independent. This does not settle the arbitrary-bundle question.

Source: https://mathoverflow.net/questions/445547
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_445547

theorem main : ∀ (n : ℕ) (t : Fin (n+1) → ℝ), Function.Injective t →
    LinearIndependent ℝ (fun i : Fin (n+1) => fun j : Fin (n+1) => (t i) ^ j.val) := by sorry

end OMA.S_mo_445547