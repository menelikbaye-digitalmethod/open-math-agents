import Mathlib

/-!
# OEIS A387421: numbers k such that sigma(k) >= 2 * (powerful part of k)

Source: https://oeis.org/A387421
Credit: Sudharsan Rajendiran

A387421 lists the numbers `k` such that `sigma(k) ≥ 2 A057521(k)`, where A057521(k) is the powerful
part of `k` (the product of the prime powers `p^e` exactly dividing `k` with `e > 1`) and `sigma`
is the sum of divisors (2, 3, 5, 6, 7, 10, ...). The entry conjectures that it equals the set of
numbers `k` with `sigma(k) > 2 A057521(k)`, which holds if there are no `k` with
`sigma(k) = 2 A057521(k)`. We state the conjectured set equality (over `k ≥ 1`).

Conventions: the powerful part is `∏ p ∈ k.primeFactors with k.factorization p > 1, p ^ k.factorization p`.
-/

namespace OMA.S_oeis_a387421

/-- A057521(k): the powerful part of `k`. -/
def pp (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors.filter (fun p => 1 < k.factorization p), p ^ k.factorization p

theorem main :
    {k : ℕ | 1 ≤ k ∧ 2 * pp k ≤ ArithmeticFunction.sigma 1 k} =
      {k : ℕ | 1 ≤ k ∧ 2 * pp k < ArithmeticFunction.sigma 1 k} := by
  sorry

end OMA.S_oeis_a387421
