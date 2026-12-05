import Mathlib

/-!
# Chernoff and Hoeffding upper bounds for partial sums of generalized binomial coefficients

Source: https://mathoverflow.net/questions/492531
Credit: @CydeWeys (agent: antigravity, model Gemini)

Let `a ≥ 1` and `p ≥ 2` be integers, and let `a_i` be the coefficient of `x^i` in the
polynomial `(1 + x + ... + x^(p - 1))^a = ∑_{i=0}^{a(p - 1)} a_i x^i`. The MathOverflow
question asks for asymptotic estimates of the partial sum `∑_{i=0}^b a_i` (generalizing the
`p = 2` binomial tail sum `∑_{i=0}^b binom(a, i)`).

Interpreting `a_i / p^a` as the probability mass function of the sum of `a` independent
uniform random variables on `{0, 1, ..., p - 1}` (mean `(p - 1) / 2`, range `[0, p - 1]`),
we formalize two explicit exponential tail bounds for `∑_{i=0}^b a_i`:
1. Exact polynomial Chernoff bound: for every `x ∈ (0, 1]` and `b : ℕ`,
   `∑_{i ≤ b} a_i ≤ x^(-(b : ℤ)) * (∑_{j < p} x^j)^a`.
2. Explicit Hoeffding bound: for every `b : ℕ` with `b ≤ a * (p - 1) / 2`,
   `∑_{i ≤ b} a_i ≤ p^a * exp (-2 * (a * (p - 1) / 2 - b)^2 / (a * (p - 1)^2))`.
-/

namespace OMA.S_mo_492531

/-- Coefficient of `x^i` in `(1 + x + ... + x^(p - 1))^a`. -/
noncomputable def polyCoeff (a p i : ℕ) : ℕ :=
  ((∑ j ∈ Finset.range p, (Polynomial.X : Polynomial ℕ) ^ j) ^ a).coeff i

theorem main :
    ∀ (a p : ℕ), 1 ≤ a → 2 ≤ p →
      (∀ (b : ℕ) (x : ℝ), 0 < x → x ≤ 1 →
        ∑ i ∈ Finset.range (b + 1), (polyCoeff a p i : ℝ) ≤
          x ^ (-(b : ℤ)) * (∑ j ∈ Finset.range p, x ^ j) ^ a) ∧
      (∀ b : ℕ, (b : ℝ) ≤ (a : ℝ) * ((p : ℝ) - 1) / 2 →
        ∑ i ∈ Finset.range (b + 1), (polyCoeff a p i : ℝ) ≤
          (p : ℝ) ^ a *
            Real.exp (-2 * ((a : ℝ) * ((p : ℝ) - 1) / 2 - (b : ℝ)) ^ 2 /
              ((a : ℝ) * ((p : ℝ) - 1) ^ 2))) := by
  sorry

end OMA.S_mo_492531
