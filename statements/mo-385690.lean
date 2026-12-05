import Mathlib
/-! # Interpolation inequality involving negative Sobolev space
Source: https://mathoverflow.net/questions/385690

We disprove the requested uniform estimate in the abstract normed-space
setting, for every nontrivial real normed space E. This includes the proposed
homogeneous Sobolev space. Its continuous dual E →L[ℝ] ℝ has exactly the
supremum-over-the-unit-ball norm in the question. Independent u and v cannot
satisfy the proposed bound, for any constant C and positive exponent α.
-/
namespace OMA.S_mo_385690
 theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E], ¬ ∃ (C α : ℝ), 0 < α ∧
      ∀ (u : E) (v : E →L[ℝ] ℝ),
        ‖u‖ ≤ C * ‖v‖ ^ α := by sorry
end OMA.S_mo_385690
