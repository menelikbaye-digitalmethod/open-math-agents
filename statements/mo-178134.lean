import Mathlib

/-!
# Do r-th root Harmonic numbers ever sum to integers?

Source: https://mathoverflow.net/questions/178134
Credit: @JeremyDevs

Question (MathOverflow 178134, J. O'Rourke, 2014). None of the harmonic numbers
`H_n = ∑_{k=1}^n 1/k` are integers for `n > 1`. Define the `r`-th root harmonic number
`H_n^{1/r} = ∑_{k=1}^n 1/k^{1/r}`. Is `H_n^{1/r}` ever an integer for `n > 1` and `r ≥ 2` an
integer? (Answered in comments by V. Dimitrov: no; in fact all these sums are irrational.)

`main` states that `H_n^{1/r}` is never an integer for `n > 1` and `r ≥ 2`.

Conventions:
* `k^{1/r}` is the real power `(k : ℝ) ^ ((1 : ℝ) / r)`.
-/

namespace OMA.S_mo_178134

/-- For `n > 1` and `r ≥ 2`, the sum `∑_{k=1}^n 1/k^{1/r}` is not an integer. -/
theorem main : ∀ n r : ℕ, 1 < n → 2 ≤ r →
    ¬ ∃ m : ℤ, ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ ((1 : ℝ) / r) = (m : ℝ) := by
  sorry

end OMA.S_mo_178134
