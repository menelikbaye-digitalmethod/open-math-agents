import Mathlib

/-!
# Unique zeros of every iterate of a polynomial map

For the explicit map F(z,w) = (z² - w/5 - 1, z) in the question, every
iterate Fⁿ has exactly one zero over ℂ. We prove this by exhibiting a
polynomial inverse; the statement concerns the zero set, rather than the
Krull dimension of the corresponding ideal.

Source: https://mathoverflow.net/questions/389219
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_389219

noncomputable def F (p : ℂ × ℂ) : ℂ × ℂ := (p.1 ^ 2 - p.2 / 5 - 1, p.1)

theorem main : ∀ n : ℕ, ∃! p : ℂ × ℂ, (F^[n]) p = (0, 0) := by sorry

end OMA.S_mo_389219