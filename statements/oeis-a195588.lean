import Mathlib

/-!
# A195588: a(n) = Sum_{k=0..2*n} (-1)^k * moebius(2*n-k+1) * moebius(k+1)

Source: https://oeis.org/A195588
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The sequence (offset 0) starts 1, -3, -1, 2, 3, 1, 1, 6, 0, -3, 5, 2, ...; its generating
function `A` satisfies `A(x^2) = M(x) * M(-x)` with `M(x) = Sum_{n>=0} moebius(n+1) x^n`.

Conjecture (OEIS comment): all integers appear an infinite number of times.

Formalization notes:
* `moebius` is Mathlib's `ArithmeticFunction.moebius`, with integer values.
* In the sum `k ≤ 2 n`, so the natural-number subtraction `2 * n - k` is exact.
-/

namespace OMA.S_oeis_a195588

open ArithmeticFunction

/-- A195588(n) = `∑_{k=0}^{2n} (-1)^k μ(2n - k + 1) μ(k + 1)`. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * moebius (2 * n - k + 1) * moebius (k + 1)

/-- Every integer occurs infinitely often in A195588. -/
theorem main : ∀ m : ℤ, {n : ℕ | a n = m}.Infinite := by
  sorry

end OMA.S_oeis_a195588
