import Mathlib

/-!
# A separated and strictly dense set in the real line
The standard integers give an affirmative example for the question: in
ℝ they are 1-separated and 1/2-dense (hence (1-ε)-dense for ε=1/2).
Source: https://mathoverflow.net/questions/466205
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_466205

theorem main : ∃ S : Set ℝ,
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x-y|) ∧
    (∀ x : ℝ, ∃ y ∈ S, |x-y| ≤ (1/2 : ℝ)) := by sorry
end OMA.S_mo_466205