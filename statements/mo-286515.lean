import Mathlib

/-!
# Roots of two polynomial families

For each k ≥ 0, both polynomial families Fₖ and Gₖ displayed in the question
have a real root strictly between 1 and 2. This gives a uniform elementary
property of the two families; it does not assert irreducibility or uniqueness.

Source: https://mathoverflow.net/questions/286515
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_286515

def F (k : ℕ) (x : ℝ) := x ^ (k + 3) - 2 * x ^ (k + 2) + x - 1
def G (k : ℕ) (x : ℝ) := x ^ (k + 4) - 2 * x ^ (k + 3) + x ^ (k + 2) - 1

theorem main : ∀ k : ℕ,
    (∃ x : ℝ, 1 < x ∧ x < 2 ∧ F k x = 0) ∧
    (∃ x : ℝ, 1 < x ∧ x < 2 ∧ G k x = 0) := by sorry

end OMA.S_mo_286515