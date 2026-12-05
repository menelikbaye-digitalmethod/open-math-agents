import Mathlib

/-!
# R-recursion for A249833 (similar to A235129)

Source: https://mathoverflow.net/questions/460960

Let `a(n)` be OEIS A249833: `a(n) = n! [x^n] A(x)`, where the exponential generating function
`A(x)` satisfies `A(x) = 1 + ∫ (A(x) + A(x)^2 log A(x)) dx`, that is `A(0) = 1` and
`A' = A + A^2 log A`. Let `R(0, q) = 1` and
`R(n, q) = R(n - 1, q + 1) + (q + 1) ∑_{j=0}^{q} C(q, j) R(n - 1, j)`.
The question conjectures `R(n - 1, 0) = a(n)` for `n > 0` and asks for a proof.

That conjecture is stated here for formal power series over `ℚ`, with `log A` the formal
logarithm `PowerSeries.logOf A` of a series with constant coefficient `1`.
-/

namespace OMA.S_mo_460960

/-- The array `R(n, q)` of the question. -/
def R : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, q => R n (q + 1) + (q + 1) * ∑ j ∈ Finset.range (q + 1), q.choose j * R n j

theorem main :
    ∀ A : PowerSeries ℚ, PowerSeries.constantCoeff A = 1 →
      PowerSeries.derivative ℚ A = A + A ^ 2 * PowerSeries.logOf A →
      ∀ n : ℕ, 0 < n → (R (n - 1) 0 : ℚ) = (n.factorial : ℚ) * PowerSeries.coeff n A := by
  sorry

end OMA.S_mo_460960
