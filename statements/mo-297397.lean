import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Computing Mertens' function in time O(sqrt(x)) - in practice

Source: https://mathoverflow.net/questions/297397
Credit: @yhay81

The question asks whether the Lagarias–Odlyzko method for computing the Mertens function
`M(x) = ∑_{n ≤ x} μ(n)` in time about `x^(1/2)` has been implemented. A comment notes as a
first step towards fast computation the identity `∑_{n=1}^{N} M(N/n) = 1`, where `N/n` is
read as `⌊N/n⌋` (and `⌊N/n⌋` takes only about `2√N` values).

Stated here is that identity: for every `N ≥ 1`,
`∑_{n = 1}^{N} M(⌊N/n⌋) = 1`, with `M(x) = ∑_{k = 1}^{x} μ(k)` for natural `x`.

Not stated here: the question itself (implementations and running times), the count of the
values of `⌊N/n⌋`, and the other identity mentioned in the comments,
`∑_{n ≤ x} |μ(n)| = ∑_{d ≤ √x} μ(d) ⌊x/d²⌋`.
-/

namespace OMA.S_mo_297397

/-- The Mertens function `M(x) = ∑_{k = 1}^{x} μ(k)`. -/
def M (x : ℕ) : ℤ := ∑ k ∈ Finset.Ioc 0 x, ArithmeticFunction.moebius k

theorem main : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Ioc 0 N, M (N / n) = 1 := by
  sorry

end OMA.S_mo_297397
