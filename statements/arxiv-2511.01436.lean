import Mathlib

namespace OMA.S_arxiv_2511_01436

open scoped BigOperators

private def normalizedMultiplicative (a : ℕ → ℂ) : Prop :=
  a 1 = 1 ∧ ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → a (m * n) = a m * a n

/-- The coefficient of `q^n` in the product of the weight `2*k`
Eisenstein series and the series with coefficients `b` and zero
constant term. This is the convolution in Section 2. -/
private noncomputable def productCoeff (k : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  b n - (4 * (k : ℂ) / (bernoulli (2 * k) : ℂ)) *
    ∑ i ∈ Finset.Ico 1 n, (ArithmeticFunction.sigma (2 * k - 1) i : ℂ) * b (n - i)

/-- Xiong, arXiv:2511.01436 (https://arxiv.org/html/2511.01436).
For modular Eisenstein weights `2*k ≥ 4`, simultaneous multiplicativity
of a normalized series with zero constant term and its product with
`E_(2*k)` can occur only at the five listed values of `k`. -/
theorem main :
    ∀ k : ℕ, 2 ≤ k → ∀ b : ℕ → ℂ, b 0 = 0 → normalizedMultiplicative b →
      normalizedMultiplicative (productCoeff k b) →
      k ∈ ({2, 3, 4, 5, 7} : Finset ℕ) := by
  sorry

end OMA.S_arxiv_2511_01436
