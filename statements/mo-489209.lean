import Mathlib

/-!
# A binomial probability inequality from the generalized coupon collector problem

Source: https://mathoverflow.net/questions/489209

Let `k, l` be positive integers with `k > l` and set `n = k + l`. Suppose `p ∈ (0, 1)` solves
the optimality equation
`p^2 / (1 - p)^2 = (k * Pr(X ≤ k)) / (l * Pr(X ≥ k))`
where `X ~ Binomial(n, p)`. Then `Pr(Y ≤ k - 1) ≥ p`, where `Y ~ Binomial(n - 1, p)`.
-/

namespace OMA.S_mo_489209

/-- Lower tail probability `Pr(X ≤ r)` for `X ~ Binomial(n, p)`. -/
def binomLe (n r : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- Upper tail probability `Pr(X ≥ r)` for `X ~ Binomial(n, p)`. -/
def binomGe (n r : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc r n, (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- If `k > l ≥ 1` and `p ∈ (0, 1)` solves `p^2 / (1 - p)^2 = k * Pr(X ≤ k) / (l * Pr(X ≥ k))`
for `X ~ Binomial(k + l, p)`, then `Pr(Y ≤ k - 1) ≥ p` for `Y ~ Binomial(k + l - 1, p)`. -/
theorem main :
    ∀ (k l : ℕ) (p : ℝ),
      1 ≤ l → l < k → 0 < p → p < 1 →
      p ^ 2 / (1 - p) ^ 2 =
        ((k : ℝ) * binomLe (k + l) k p) / ((l : ℝ) * binomGe (k + l) k p) →
      p ≤ binomLe (k + l - 1) (k - 1) p := by
  sorry

end OMA.S_mo_489209
