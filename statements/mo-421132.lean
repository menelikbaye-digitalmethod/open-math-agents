import Mathlib

/-!
The question asks about the Hahn–Banach theorem and Banach limits. This file states the
Hahn–Banach extension theorem for real normed spaces: a continuous linear functional on a subspace
extends to the whole space with the same norm.

Source: https://mathoverflow.net/questions/421132
-/

namespace OMA.S_mo_421132

/-- The Hahn–Banach extension theorem. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Subspace ℝ E)
    (f : StrongDual ℝ p), ∃ g : StrongDual ℝ E, (∀ x : p, g x = f x) ∧ ‖g‖ = ‖f‖ := by
  sorry

end OMA.S_mo_421132
