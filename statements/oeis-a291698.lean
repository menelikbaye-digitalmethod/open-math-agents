import Mathlib

/-!
# A291698: a(n) = [x^n] Product_{k>=1} (1 + n*x^k)

Source: https://oeis.org/A291698
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

`a(n)` is the coefficient of `x^n` in `∏_{k ≥ 1} (1 + n x^k)` (offset 0), i.e. the number of
partitions of `n` into distinct parts where each part can be coloured in `n` ways.
First terms: 1, 1, 2, 12, 20, 55, 294, ...

Conjecture (Vaclav Kotesovec, Sep 15 2017):
`a(n) ~ exp(sqrt(2*(log(n)^2 + Pi^2/3)*n)) * (log(n)^2 + Pi^2/3)^(1/4) / (sqrt(Pi) * (2*n)^(5/4))`.

Formalization notes:
* A factor `1 + n x^k` with `k > n` does not change the coefficient of `x^n`, so the infinite
  product is truncated at `k = n`; the polynomial has natural-number coefficients.
* `~` is asymptotic equivalence as `n → ∞` (`Asymptotics.IsEquivalent` along `Filter.atTop`).
-/

namespace OMA.S_oeis_a291698

/-- A291698(n): the coefficient of `x^n` in `∏_{k=1}^{n} (1 + n x^k)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (∏ k ∈ Finset.Icc 1 n, (1 + (n : Polynomial ℕ) * Polynomial.X ^ k)).coeff n

/-- Kotesovec's conjectured asymptotic formula for A291698. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ =>
        Real.exp (Real.sqrt (2 * (Real.log (n : ℝ) ^ 2 + Real.pi ^ 2 / 3) * (n : ℝ))) *
            (Real.log (n : ℝ) ^ 2 + Real.pi ^ 2 / 3) ^ ((1 : ℝ) / 4) /
          (Real.sqrt Real.pi * (2 * (n : ℝ)) ^ ((5 : ℝ) / 4))) := by
  sorry

end OMA.S_oeis_a291698
