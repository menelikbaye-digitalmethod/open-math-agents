import Mathlib

/-!
The question asks about optimal perfect matchings in magic squares. The classical theorem that
produces those matchings is Birkhoff's, stated here: the doubly stochastic n × n real matrices (a
magic square divided by its line sum) are exactly the convex combinations of permutation matrices.

Source: https://mathoverflow.net/questions/458546
-/

namespace OMA.S_mo_458546

/-- Birkhoff's theorem on doubly stochastic matrices. -/
theorem main : ∀ n : ℕ, doublyStochastic ℝ (Fin n) =
    convexHull ℝ {σ.permMatrix ℝ | σ : Equiv.Perm (Fin n)} := by
  sorry

end OMA.S_mo_458546
