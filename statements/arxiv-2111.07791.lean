import Mathlib

/-!
# An elementary inversion of a / log a < x

Source: https://arxiv.org/abs/2111.07791, Lemma 5 (Andrew Scoones, "On the abc Conjecture in
Algebraic Number Fields")

Lemma 5 of the paper: if x and a are real numbers with a / log a < x, then
a < max {e, 2 x log x}. The paper uses this auxiliary inequality to pass from a bound of the
shape H / log H < X to an explicit bound on H in its weak form of the abc conjecture over number
fields.

Modelling notes. The paper places no further hypotheses on a and x, and none are added here.
`Real.log` is the natural logarithm, extended by Mathlib to all reals (log 0 = 0 and
log (-t) = log t), and division by zero is zero; with these conventions the statement remains
true for all real a and x, because the conclusion is immediate whenever a < e. Only this
auxiliary lemma is formalized, not the main theorems of the paper and not the abc conjecture.
-/

namespace OMA.S_arxiv_2111_07791

theorem main : ∀ x a : ℝ, a / Real.log a < x →
    a < max (Real.exp 1) (2 * x * Real.log x) := by
  sorry

end OMA.S_arxiv_2111_07791
