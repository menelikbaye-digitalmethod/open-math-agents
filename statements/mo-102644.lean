import Mathlib

/-!
# A compact fundamental interval in dimension one

Source: https://mathoverflow.net/questions/102644
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

On the hyperbolic line in a distance coordinate, reflections around
0 and 1 are involutions and their product is translation by 2. For
the resulting reflection and translation orbit relation, every point
has exactly one representative in [0,1].
-/

namespace OMA.S_mo_102644

noncomputable def reflectZero (x : ℝ) : ℝ := -x
noncomputable def reflectOne (x : ℝ) : ℝ := 2-x

def orbit (x y : ℝ) : Prop :=
  ∃ k : ℤ, x = y+2*k ∨ x = -y+2*k

theorem main :
    Function.Involutive reflectZero ∧ Function.Involutive reflectOne ∧
    (∀ x, reflectOne (reflectZero x) = x+2) ∧
    ∀ x, ∃! y : ℝ, (0 ≤ y ∧ y ≤ 1) ∧ orbit x y := by
  sorry

end OMA.S_mo_102644