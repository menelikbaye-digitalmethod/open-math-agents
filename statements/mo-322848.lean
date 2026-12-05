import Mathlib

/-!
# Unimodality of the specialized Eulerian polynomials of MO322848

Source: https://mathoverflow.net/questions/322848
Credit: @matteson

This is question2, for the family defined by the displayed q-exponential
generating function. Its later specialized example list has an index shift:
its second through fifth polynomials are B_1 through B_4 of that generating
function. The generic examples and the linked earlier question MO252156 agree
with the generating function. We keep that definition and the universal
unimodality question, which is unaffected by shifting the example list.

To avoid dividing by vanishing q-factorials at q=-1, first multiply out the
generating-function denominator and equate coefficients of z^n/(q)_n:
(1-t) B_n = sum(k=1..n) [n choose k]_q *
  ((1-t^k)(t^(n-k)+t) - 2^k(t^k-t)B_(n-k)), with B_0=0.
Divide by1-t using S_k=1+t+...+t^(k-1), and only then specialize q=-1.
This gives exactly the recurrence below. The specialized Gaussian binomials
are defined by q-Pascal, so no removable singularities are evaluated as zero.
-/

namespace OMA.S_mo_322848

open scoped BigOperators
open Polynomial

/-- The Gaussian binomial coefficient [n choose k]_q evaluated at q=-1. -/
def gaussianMinusOne : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
      gaussianMinusOne n k + (-1) ^ (k + 1) * gaussianMinusOne n (k + 1)

/-- 1+t+...+t^(k-1), zero when k=0. -/
noncomputable def geometricPolynomial (k : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range k, X ^ j

/-- B_n(t,-1) of the source's defining generating function. -/
noncomputable def eulerianMinusOne : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 =>
      ∑ k : Fin (n + 1),
        C (gaussianMinusOne (n + 1) (k.val + 1)) *
          (geometricPolynomial (k.val + 1) * (X ^ (n - k.val) + X) +
            C ((2 : ℤ) ^ (k.val + 1)) * X * geometricPolynomial k.val *
              eulerianMinusOne (n - k.val))
termination_by n => n

/-- The coefficients, including both endpoint coefficients, are unimodal. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ m : ℕ, m ≤ n ∧
        MonotoneOn (fun j => (eulerianMinusOne n).coeff j) (Set.Icc 0 m) ∧
        AntitoneOn (fun j => (eulerianMinusOne n).coeff j) (Set.Icc m n) := by
  sorry

end OMA.S_mo_322848
