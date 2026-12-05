import Mathlib

/-!
# Rationality of coefficients of a rational-valued combination of rational polynomials
(Lemma 10.2)

Source: arXiv:2104.07339, Borys Kuca, "On several notions of complexity of polynomial
progressions", Lemma 10.2.

This file formalizes a PROVEN result of the paper (Lemma 10.2), not the catalogue's open
conjecture. The catalogue sentence is: "We conjecture that these four notions are equivalent, which
would give a purely algebraic criterion for determining the smallest Host-Kra factor or the
smallest Gowers norm controlling a given progression."

Lemma 10.2 (verbatim). "Let a_1, ..., a_s be nonzero real numbers. Let Q_1, ..., Q_s ∈ Q[x, y] be
linearly independent polynomials, and suppose that Q = a_1 Q_1 + ... + a_s Q_s takes values in Q.
Then a_i ∈ Q for all 1 ⩽ i ⩽ s."

Translation choices:
* `Q_1, ..., Q_s` are `Q : Fin s → MvPolynomial (Fin 2) ℚ` (variables `x = X 0`, `y = X 1`), and
  `Q(x, y)` is evaluated over `ℝ` with `MvPolynomial.aeval`. Any `s` is allowed.
* "Linearly independent": over `ℚ` (`LinearIndependent ℚ Q`). The paper's proof uses that the
  rational coefficient matrix of the `Q_i` has full column rank; for polynomials with rational
  coefficients, linear independence over `ℚ` and over `ℝ` coincide.
* "Takes values in Q": the paper does not spell out the domain. Its proof uses the values at
  integer points (rationality of the coefficients in the binomial basis `C(x,k) C(y,l)`, i.e.
  finite differences on a grid). We assume only that `Q(x, y) ∈ ℚ` for all NATURAL numbers
  `x, y`. This is the weakest of the natural readings (`ℕ²`, `ℤ²`, `ℚ²`), so the statement
  implies the lemma under each of them.
-/

namespace OMA.S_arxiv_2104_07339

open MvPolynomial in
/-- Lemma 10.2 of arXiv:2104.07339. -/
theorem main : ∀ (s : ℕ) (a : Fin s → ℝ) (Q : Fin s → MvPolynomial (Fin 2) ℚ),
    (∀ i, a i ≠ 0) → LinearIndependent ℚ Q →
    (∀ x y : ℕ, ∃ r : ℚ, ∑ i, a i * aeval ![(x : ℝ), (y : ℝ)] (Q i) = r) →
    ∀ i, ∃ r : ℚ, a i = r := by
  sorry

end OMA.S_arxiv_2104_07339
