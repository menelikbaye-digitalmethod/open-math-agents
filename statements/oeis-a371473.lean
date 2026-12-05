import Mathlib

/-!
# OEIS A371473: add n if squarefree, otherwise take the squarefree kernel

Source: https://oeis.org/A371473
Credit: Sudharsan Rajendiran

A371473: `a(1) = 1`; for `n > 1`, if `a(n-1)` is squarefree, `a(n) = a(n-1) + n`, otherwise
`a(n)` is the squarefree kernel of `a(n-1)`. The author of the entry conjectures that all
squarefree numbers appear in the sequence (first occurrence of 2 is at `a(766) = 2`).

Conventions: offset 1; `a 0 = 0` is a junk value that is never used (the recursion starts from
`a 1 = 1`, and the claim quantifies over `n ≥ 1`). The squarefree kernel of `m` is the product of
the distinct primes dividing `m`, `∏ p ∈ m.primeFactors, p`. In `ℕ`, `Squarefree 0` is false, so
the claim concerns positive squarefree numbers.
-/

namespace OMA.S_oeis_a371473

/-- The squarefree kernel (radical) of `m`: the product of the distinct primes dividing `m`. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- A371473(n) for `n ≥ 1` (`a 0 = 0` is a junk value). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => if Squarefree (a (n + 1)) then a (n + 1) + (n + 2) else rad (a (n + 1))

theorem main : ∀ m : ℕ, Squarefree m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a371473
