import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Evaluating ∑ n^k n! in p-adics, and its connection to the summation of divergent series

Source: https://mathoverflow.net/questions/415025
Credit: @yhay81

The question starts from the identity `∑_{n=1}^∞ n · n! = -1` in the `p`-adic numbers and asks
how such `p`-adic sums relate to regularized divergent series over the reals. The last comment
on the question notes that `∑ n · n!` and `∑ n! (n^2 + 1)` simply telescope, since
`n · n! = (n+1)! - n!` and `n! (n^2+1) = (n+1)! n - n! (n-1)`; the second telescoping gives
`∑_{n=0}^∞ n! (n^2 + 1) = 1`.

Stated here, for every prime `p`: in `ℚ_[p]` the partial sums of `∑ n · n!` tend to `-1` (the
term `n = 0` is `0`, so starting at `n = 0` or `n = 1` is the same), and the partial sums of
`∑_{n ≥ 0} n! (n^2 + 1)` tend to `1`.

Not stated here: the question's real regularization by integrals, the sum `∑ n!` (which the
comments say has no known closed form), and the general `∑ n^k n!`.
-/

namespace OMA.S_mo_415025

/-- In `ℚ_[p]`, `∑_{n ≥ 1} n · n! = -1` and `∑_{n ≥ 0} n! (n^2 + 1) = 1`, as limits of
partial sums. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n * n.factorial : ℕ) : ℚ_[p]))
          Filter.atTop (nhds (-1)) ∧
        Filter.Tendsto
          (fun N : ℕ => ∑ n ∈ Finset.range N, ((n.factorial * (n ^ 2 + 1) : ℕ) : ℚ_[p]))
          Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_415025
