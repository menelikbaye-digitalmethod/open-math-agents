import Mathlib

/-!
The question asks how to extend Akemann's non-commutative Urysohn lemma. This file states the
classical Urysohn lemma it generalizes: in a normal space, disjoint closed sets s and t are
separated by a continuous f : X → [0, 1] with f = 0 on s and f = 1 on t.

Source: https://mathoverflow.net/questions/222116
-/

namespace OMA.S_mo_222116

/-- Urysohn's lemma for normal spaces. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [NormalSpace X] (s t : Set X), IsClosed s →
    IsClosed t → Disjoint s t →
    ∃ f : C(X, ℝ), Set.EqOn f 0 s ∧ Set.EqOn f 1 t ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := by
  sorry

end OMA.S_mo_222116
