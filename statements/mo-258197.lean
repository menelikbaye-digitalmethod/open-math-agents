import Mathlib

/-!
# Claim in OEIS will give some results about Legendre's and Brocard's conjectures

Source: https://mathoverflow.net/questions/258197
Credit: @JeremyDevs

Question (MathOverflow 258197, 2016). OEIS A108309: consider the triangle of odd numbers where
the `n`-th row has the next `n` odd numbers; the sequence is the number of primes in the `n`-th
row. A comment in the OEIS claims that, except for the initial term, `a(n) ≥ 2`. Question: is it
true that `A108309(n) ≥ 2` except for the initial term?

`main` states the affirmative answer.

Conventions:
* The `n`-th row of the triangle (`1; 3, 5; 7, 9, 11; ...`) consists of the odd numbers
  `n^2 - n + 1 + 2i` for `i < n`; the claim is for `n ≥ 2`.
-/

namespace OMA.S_mo_258197

/-- For `n ≥ 2`, the `n`-th row `n^2 - n + 1, n^2 - n + 3, ..., n^2 + n - 1` of the triangle of
odd numbers contains at least two primes. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card := by
  sorry

end OMA.S_mo_258197
