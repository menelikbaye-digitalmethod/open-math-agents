import Mathlib

/-!
The question asks how the Hahn-Banach theorem relates to an "axiom of probabilistic choice". This
file states the Hahn-Banach extension theorem over ℝ: every continuous linear functional on a
subspace of a normed space extends to the whole space with the same norm.

Source: https://mathoverflow.net/questions/281142
-/

namespace OMA.S_mo_281142

/-- Hahn-Banach: a continuous linear functional on a subspace extends with the same norm. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Subspace ℝ E)
    (f : p →L[ℝ] ℝ), ∃ g : E →L[ℝ] ℝ, (∀ x : p, g x = f x) ∧ ‖g‖ = ‖f‖ := by
  sorry

end OMA.S_mo_281142
