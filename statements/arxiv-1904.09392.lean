import Mathlib

/-!
# Algebraic numbers of degree at least 3 are not badly approximable

Source: https://arxiv.org/abs/1904.09392
(Rational Approximations to Certain Algebraic Numbers)
Credit: @faddat

From the abstract: W. M. Schmidt conjectured that for any theta with deg theta >= 3,
there is no constant C = C(theta) so that |p - q theta| > C q^(-1) for every rational
p/q. Equivalently, the sequence of partial quotients of the continued fraction of a real
algebraic number of degree at least 3 is unbounded.

Here theta is a real algebraic number, deg theta is its degree over the rationals,
C is a positive constant, and p/q ranges over rationals with integer p and positive
integer q.

Note: the statement formalised is the conjecture as quoted in the abstract. The paper
itself claims effective constants C(theta) for some families of theta, which would
contradict the conjecture; that claim is not part of this statement.
-/

namespace OMA.S_arxiv_1904_09392

/-- Conjecture: for a real algebraic number `θ` of degree at least `3` there is no
constant `C > 0` with `|p - q θ| > C / q` for all integers `p` and positive integers `q`. -/
theorem main : ∀ θ : ℝ, IsAlgebraic ℚ θ → 3 ≤ (minpoly ℚ θ).natDegree →
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      C / (q : ℝ) < |(p : ℝ) - (q : ℝ) * θ| := by
  sorry

end OMA.S_arxiv_1904_09392
