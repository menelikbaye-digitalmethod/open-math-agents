import Mathlib

namespace OMA.S_mo_210709

/-- Two identities involving sums of Catalan numbers `C_i = catalan i`, asked about on
MathOverflow (question 210709):

(1) for every `n ≥ 1`,
`binom(2n, n) + binom(2n, n-1) = ∑_{i=0}^{n-1} (4i+3) C_i C_{n-i-1}`;

(2) for every `n ≥ 1` and every `k` with `n ≤ k ≤ 2n-1`,
`(k-n+1)/n * binom(2n, k+1) = ∑_{i=0}^{2n-1-k} (2k-2n+1)/(k-i) * binom(2(n-i-1), k-i-1) * C_i`.

In (2) all natural-number differences are nonnegative in the stated range, and the
equation is read in `ℚ`. The statement asserts that both identities hold. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (2 * n).choose n + (2 * n).choose (n - 1) =
        ∑ i ∈ Finset.range n, (4 * i + 3) * catalan i * catalan (n - i - 1)) ∧
    (∀ n k : ℕ, 1 ≤ n → n ≤ k → k ≤ 2 * n - 1 →
      ((k - n + 1 : ℕ) : ℚ) / n * ((2 * n).choose (k + 1) : ℚ) =
        ∑ i ∈ Finset.range (2 * n - k),
          ((2 * k - 2 * n + 1 : ℕ) : ℚ) / ((k - i : ℕ) : ℚ) *
            ((2 * (n - i - 1)).choose (k - i - 1) : ℚ) * (catalan i : ℚ)) := by
  sorry

end OMA.S_mo_210709
