import Mathlib

/-!
# OEIS A375457: a(n) ~ c * n^n with c = (e-1)/exp(exp(-1))

Source: https://oeis.org/A375457
Credit: @max-otc

The g.f. A(x) = ∑ a(n) x^n (offset 0) is characterised by: for every n ≥ 1, the sum of the first n
coefficients (those of x^0, ..., x^(n-1)) of A(x/n)^n equals n. This determines a uniquely
(a(0) = 1 is forced by n = 1). The claim, as conjectured by Kotesovec: a(n) ~ c * n^n with
c = (exp 1 - 1) / exp (exp (-1)) ≈ 1.18939576, stated as a(n) / n^n → c.
Not stated here: nothing; the sequence is given by its characterising property over ℝ.
-/

namespace OMA.S_oeis_a375457

/-- `a` satisfies the defining property: for each n ≥ 1, the sum of the coefficients of
`x^0..x^(n-1)` in `A(x/n)^n` equals `n`, where `A(x/n) = ∑ a k / n^k x^k`. -/
def IsA375457 (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Finset.range n,
      PowerSeries.coeff k ((PowerSeries.mk (fun j => a j / (n : ℝ) ^ j)) ^ n) = (n : ℝ)

theorem main : ∀ a : ℕ → ℝ, IsA375457 a →
    Filter.Tendsto (fun n : ℕ => a n / ((n : ℝ) ^ n)) Filter.atTop
      (nhds ((Real.exp 1 - 1) / Real.exp (Real.exp (-1)))) := by
  sorry

end OMA.S_oeis_a375457
