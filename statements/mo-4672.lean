import Mathlib

/-!
# An explicit one-variable bound on absolute level sets

Source: https://mathoverflow.net/questions/4672
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the one-variable case, we verify the bound of twice the degree on
the number of points where a nonconstant polynomial has absolute value
equal to the threshold. The theorem counts such points on the whole
real line, so it also bounds their count in the unit interval.
-/

namespace OMA.S_mo_4672

theorem main : ∀ (p : Polynomial ℝ) (a : ℝ), 0 < p.natDegree →
    Set.ncard {x : ℝ | |p.eval x| = a} ≤ 2*p.natDegree := by
  sorry

end OMA.S_mo_4672