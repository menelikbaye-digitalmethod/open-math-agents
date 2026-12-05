import Mathlib

/-!
# The zero projection always lies in the stated hyperplane

Under the literal definition of projection in the question, the zero vector
is a projection of every integer vector and lies in the sum-zero hyperplane.
Hence the stated event that their intersection is empty never occurs. A
variant excluding the zero projection would be a different question.

Source: https://mathoverflow.net/questions/150688
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_150688

theorem main : ∀ (n : ℕ) (c : Fin n → ℤ), ∃ p : Fin n → ℤ,
    (∀ i, p i ≠ c i → p i = 0) ∧ (∑ i : Fin n, p i) = 0 := by sorry

end OMA.S_mo_150688