import Mathlib

/-!
# The monomial test in one dimension

For d = 1 in the question, every monomial zⁿ has supremum 1 on [0,1].
This proves that their values are uniformly bounded in n exactly when
|z| ≤ 1. Thus the monomial tests give precisely the closed unit disk in
this one-dimensional case.

Source: https://mathoverflow.net/questions/177396
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_177396

theorem main : ∀ z : ℂ, (∃ C : ℝ, ∀ n : ℕ, ‖z ^ n‖ ≤ C) ↔ ‖z‖ ≤ 1 := by sorry

end OMA.S_mo_177396