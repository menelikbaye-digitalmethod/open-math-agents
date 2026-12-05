import Mathlib

/-!
# Minimum degree of a nonnegative polynomial uniformly approximating two constant values on two disjoint closed intervals

Source: https://mathoverflow.net/questions/219699
Credit: @faddat

The question: This is a one-dimensional problem over R. Given y_0, y_1 >= 0 with y_0 != y_1, and
closed intervals I_0 and I_1 with I_0 and I_1 disjoint, define f(x) = y_i if x is
in I_i for i in {0,1} (so f is defined only on the two intervals). Given epsilon > 0, what is the minimum degree (in terms of epsilon) of a
nonnegative polynomial that epsilon-approximates f uniformly? I.e., the approximating polynomial
should not differ by more than epsilon from f where f is defined, and on the rest of R, it should
just be nonnegative. I am interested in both upper and lower bounds. In particular, is
O(log(1/epsilon)) possible? If not, why not?

We formalise the explicitly asked precise claim: degree O(log(1/epsilon)) is possible, including
the nonnegativity constraint on all of R (which the posted answer left open).

Interpretation choices.
* The intervals are compact (the question speaks of approximation on multiple compact sets):
  I_0 = [a, b] and I_1 = [c, d] with a <= b and c <= d, and they are disjoint. Either may lie to
  the left of the other.
* The O-constant C may depend on y_0, y_1 and the two intervals but not on epsilon, and the
  O(log(1/epsilon)) bound is asserted for all 0 < epsilon <= 1/2 (the regime epsilon -> 0; the
  restriction to epsilon <= 1/2 keeps log(1/epsilon) bounded away from 0).
* The degree is `Polynomial.natDegree`; nonnegative means p(x) >= 0 for every real x.
-/

namespace OMA.S_mo_219699

/-- For two disjoint compact intervals and distinct nonnegative target values, nonnegative
polynomials of degree O(log(1/epsilon)) approximate the two-valued step function within epsilon. -/
theorem main : ∀ (y0 y1 a b c d : ℝ), 0 ≤ y0 → 0 ≤ y1 → y0 ≠ y1 → a ≤ b → c ≤ d →
    Disjoint (Set.Icc a b) (Set.Icc c d) →
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ p : Polynomial ℝ, (p.natDegree : ℝ) ≤ C * Real.log (1 / ε) ∧
        (∀ x : ℝ, 0 ≤ p.eval x) ∧
        (∀ x ∈ Set.Icc a b, |p.eval x - y0| ≤ ε) ∧
        (∀ x ∈ Set.Icc c d, |p.eval x - y1| ≤ ε) := by
  sorry

end OMA.S_mo_219699
