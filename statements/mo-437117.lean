import Mathlib

/-!
# The intermediate value theorem

The question asks whether the intermediate value theorem holds internally in Johnstone's topological
topos. Formalized here: the classical theorem: a function continuous on `[a, b]` takes every value
between `f a` and `f b` on `[a, b]`.

Source: https://mathoverflow.net/questions/437117
-/

namespace OMA.S_mo_437117

theorem main : ∀ (a b : ℝ) (f : ℝ → ℝ), a ≤ b → ContinuousOn f (Set.Icc a b) →
    Set.Icc (f a) (f b) ⊆ f '' Set.Icc a b := by
  sorry

end OMA.S_mo_437117
