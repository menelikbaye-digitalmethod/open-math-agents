import Mathlib

/-!
# Commutators of invertible affine functions

For the invertible affine functions f(x) = ax + b and g(x) = cx + d,
the commutator f⁻¹(g⁻¹(f(g(x)))) from the question is a translation.
This gives the translation and all of its iterates, a special case of the
question about displacement and repeated application.

Source: https://mathoverflow.net/questions/412045
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_412045

noncomputable def affcomm (a b c d : ℝ) (x : ℝ) : ℝ := (((a * (c * x + d) + b - d) / c) - b) / a

theorem main : ∀ a b c d : ℝ, a ≠ 0 → c ≠ 0 → ∀ n : ℕ, ∀ x : ℝ,
    ((affcomm a b c d)^[n]) x = x + n * ((a * d + b - d - b * c) / (a * c)) := by sorry

end OMA.S_mo_412045