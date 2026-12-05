import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Real.Basic

/-!
# Sums of Λ(n) or μ(n) with hyperbolic-function weights: surprise!

Source: https://mathoverflow.net/questions/434018
Credit: @yhay81

The question asks about sums of `μ(n)` and `Λ(n)` with hyperbolic weights such as
`1 - tanh(n/x)`. In a comment Terry Tao compares them with rough weights: the identity
`∑_n ⌊x/n⌋ μ(n) = 1` implies `|∑_{n ≤ x} μ(n)/n| ≤ 1`.

That comment is stated here for every integer `x = N ≥ 1`: (a) `∑_{n=1}^{N} μ(n) ⌊N/n⌋ = 1`
(with `N / n` the floor division of natural numbers), and (b) `|∑_{n=1}^{N} μ(n)/n| ≤ 1`.
Real `x ≥ 1` give the same sums as `N = ⌊x⌋`.

Not stated here: the question's hyperbolic-weight sums and their applications, and the other
remarks in the comments (Mertens' theorem from `∑ ⌊x/n⌋ Λ(n) = log ⌊x⌋!`, Chebyshev-type
bounds).
-/

namespace OMA.S_mo_434018

open ArithmeticFunction

/-- `∑_{n ≤ N} μ(n) ⌊N/n⌋ = 1`, and hence `|∑_{n ≤ N} μ(n)/n| ≤ 1`. -/
theorem main :
    ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ) * ((N / n : ℕ) : ℤ) = 1 ∧
        |∑ n ∈ Finset.Icc 1 N, ((moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ 1 := by
  sorry

end OMA.S_mo_434018
