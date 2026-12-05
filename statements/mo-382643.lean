import Mathlib

/-!
# How can collections of rational zeta series that are equal to $\sum_{n=2}^{\infty} (\zeta(n) - 1)^{p}$ be obtained?

Source: https://mathoverflow.net/questions/382643
Credit: @bry789123-star

The post starts from the classical identity (1): the series
`sum_{n=2}^infty (zeta(n) - 1)` converges and its sum is `1`.  That identity is
stated here, with the index shifted by two (the `n`-th term is
`zeta(n + 2) - 1` for `n = 0, 1, 2, ...`), as a `HasSum` statement.
The post's wider question (rational zeta series equal to the sums of the
`p`-th powers `(zeta(n) - 1)^p`) is not what is stated.
-/

namespace OMA.S_mo_382643

theorem main : HasSum (fun n : ℕ => riemannZeta ((n : ℂ) + 2) - 1) 1 := by
  sorry

end OMA.S_mo_382643
