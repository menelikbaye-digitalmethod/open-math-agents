import Mathlib

/-!
# OEIS A143106: odd degrees with a unique extremal positive polynomial on x + y = 1

Source: https://oeis.org/A143106
Credit: Sudharsan Rajendiran

A143106 lists the odd degrees `d` for which, up to swapping the variables, there is a unique
polynomial `p(x, y)` of degree `d` with positive coefficients, with `p(x, y) = 1` whenever
`x + y = 1`, and whose number of terms is minimal, namely `(d + 3)/2` (data 1, 3, 5, 9, 17, 21).
The entry (Jiri Lebl, 2008) states that the sequence is conjectured to be infinite. We state
that the set of such degrees is infinite.

Conventions: polynomials are `MvPolynomial (Fin 2) ℝ` with variables `x = X 0`, `y = X 1`;
positive coefficients means every coefficient in the support is `> 0`; the degree is the total
degree; the number of terms is the cardinality of the support; `p = 1` on `x + y = 1` is
`∀ t, p(t, 1 - t) = 1`. Up to swapping means any two extremal polynomials are equal or obtained
from each other by exchanging `x` and `y`. We include the existence of an extremal polynomial
(known to hold for every odd `d`) in the defining property.
-/

namespace OMA.S_oeis_a143106

/-- `p` is an extremal polynomial of degree `d`: positive coefficients, total degree `d`,
`(d + 3)/2` terms, and `p(t, 1 - t) = 1` for all real `t`. -/
def Extremal (d : ℕ) (p : MvPolynomial (Fin 2) ℝ) : Prop :=
  (∀ m ∈ p.support, 0 < p.coeff m) ∧ p.totalDegree = d ∧ p.support.card = (d + 3) / 2 ∧
    ∀ t : ℝ, MvPolynomial.eval ![t, 1 - t] p = 1

/-- `d` is in A143106: `d` is odd and the extremal polynomial of degree `d` exists and is
unique up to swapping the variables. -/
def InSeq (d : ℕ) : Prop :=
  Odd d ∧ (∃ p, Extremal d p) ∧
    ∀ p q, Extremal d p → Extremal d q →
      q = p ∨ q = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p

/-- Conjecture: A143106 is infinite. -/
theorem main : Set.Infinite {d : ℕ | InSeq d} := by
  sorry

end OMA.S_oeis_a143106
