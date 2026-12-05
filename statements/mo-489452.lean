import Mathlib

/-!
# A complex analogue of the James constant can take values strictly between 0 and √2

Source: https://mathoverflow.net/questions/489452
Credit: @max-otc

The question asks whether, for every complex normed space X, μ(X) = 0 or μ(X) ≥ √2, where
μ(X) = sup over unit vectors x, y of inf over |α| = 1 of ‖x + α y‖.
The asker suspects this is false but has no counterexample, so the statement is the negation:
some complex normed space X has 0 < μ(X) < √2.
Conventions: the sup is a real sSup over the set of attained values (bounded by 2; it is 0 for the
trivial space where the set is empty), and the inf is over the unit circle in ℂ.
-/

namespace OMA.S_mo_489452

/-- The constant μ(X) = sup { inf_{|α|=1} ‖x + α y‖ : ‖x‖ = ‖y‖ = 1 }. -/
noncomputable def mu (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] : ℝ :=
  sSup {r : ℝ | ∃ x y : X, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
    r = ⨅ α : {α : ℂ // ‖α‖ = 1}, ‖x + (α : ℂ) • y‖}

theorem main : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X),
    0 < mu X ∧ mu X < Real.sqrt 2 := by
  sorry

end OMA.S_mo_489452
