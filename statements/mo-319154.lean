import Mathlib

/-!
# A scaling obstruction to absorbing the quadratic gradient term

Source: https://mathoverflow.net/questions/319154

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For q=4, scaling a fixed nonzero smooth test function by ε scales the
requested quadratic gradient energy by ε² and the displayed dissipation
by ε⁴. The inequality below shows that no fixed constant can bound the
former solely by the latter uniformly under such scaling. It formalizes
the scalar scaling step, not the construction of Sobolev test functions
or estimates with additional terms or normalization assumptions.
-/
namespace OMA.S_mo_319154

theorem main : ∀ (C A B : ℝ), 0 ≤ C → 0 < A → 0 < B →
    ∃ e : ℝ, 0 < e ∧ C*A*e^4 < B*e^2 := by
  sorry
end OMA.S_mo_319154