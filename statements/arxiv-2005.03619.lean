import Mathlib

/-!
# Nonnegativity of a `q`-series related to distinct and odd partitions

Source: https://arxiv.org/abs/2005.03619
Credit: @jarrettbranch

*We conjecture that for `k > 0`, the series
`(q^2; q^2)_∞ Σ_{n ≥ k} q^{C(k,2) + (k+1)n} / (q; q)_n · [n-1, k-1]_q`
has non-negative coefficients*, where `[a, b]_q` is the Gaussian binomial coefficient.

Conventions:
* Everything is a power series in `ℚ⟦q⟧`: `1/(q; q)_n = ∏_{i=1}^n (1 - q^i)⁻¹` and
  `[a, b]_q = ∏_{i<b} (1 - q^{a-i}) · ∏_{i=1}^b (1 - q^i)⁻¹`.
* For the coefficient of `q^m` only the terms with `(k+1) n ≤ m` (so `n ≤ m`) and the factors
  `1 - q^{2i}` with `i ≤ m` of `(q^2; q^2)_∞` matter; `main` states that this coefficient,
  computed from those finitely many terms and factors, is `≥ 0` for every `m` and `k ≥ 1`.
-/

namespace OMA.S_arxiv_2005_03619

open PowerSeries

/-- `1/(q; q)_n`. -/
noncomputable def qpochInv (n : ℕ) : ℚ⟦X⟧ := ∏ i ∈ Finset.Icc 1 n, (1 - X ^ i)⁻¹

/-- The Gaussian binomial coefficient `[a, b]_q`. -/
noncomputable def gauss (a b : ℕ) : ℚ⟦X⟧ :=
  (∏ i ∈ Finset.range b, (1 - X ^ (a - i))) * ∏ i ∈ Finset.Icc 1 b, (1 - X ^ i)⁻¹

/-- The terms `n = k, …, m` of the sum. -/
noncomputable def S (k m : ℕ) : ℚ⟦X⟧ :=
  ∑ n ∈ Finset.Icc k m, X ^ (k.choose 2 + (k + 1) * n) * qpochInv n * gauss (n - 1) (k - 1)

/-- The factors `i ≤ m` of `(q^2; q^2)_∞`. -/
noncomputable def E (m : ℕ) : ℚ⟦X⟧ := ∏ i ∈ Finset.Icc 1 m, (1 - X ^ (2 * i))

/-- The conjecture of arXiv:2005.03619. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, 0 ≤ coeff m (E m * S k m) := by
  sorry

end OMA.S_arxiv_2005_03619
