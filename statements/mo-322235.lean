import Mathlib

/-!
# q-analog of $(d/dx) \binom{x}{k}$?

Source: https://mathoverflow.net/questions/322235
Credit: @bry789123-star

The post starts from the formula for the derivative of the generalized binomial
coefficient `binom(x, k) = x (x - 1) ... (x - k + 1) / k!` in the real variable `x`
(for `k` a natural number), which it states as not too hard to see:
`d/dx binom(x, k) = sum_{i=1}^{k} (1/i) * binom(x - i, k - i)`.
That exact identity is stated here, with `Ring.choose` (Mathlib's generalized
binomial coefficient) over the reals.  The post's wider question (whether there
is a nice q-analog of this formula) is not what is stated.
-/

namespace OMA.S_mo_322235

theorem main : ∀ (k : ℕ) (x : ℝ),
    deriv (fun y : ℝ => Ring.choose y k) x
      = ∑ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) * Ring.choose (x - (i : ℝ)) (k - i) := by
  sorry

end OMA.S_mo_322235
