import Mathlib

/-!
# Linearly independent metric spaces

Source: https://mathoverflow.net/questions/394047
Credit: @marcusbuffett

The property quantifies over every isometric embedding whose image avoids zero.
The answer to the existence question is negative for every space with two
distinct points. Linear independence of the indexed family is equivalent to
linear independence of the image because an isometry is injective.
-/
namespace OMA.S_mo_394047

universe u

theorem main : ∀ (X : Type u) [MetricSpace X] [Nontrivial X],
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (f : X → E),
      Isometry f ∧ 0 ∉ Set.range f ∧ ¬ LinearIndependent ℝ f := by sorry

end OMA.S_mo_394047
