import Mathlib

/-!
# A388652: smallest unused number sharing a factor and a prime exponent with the previous term

Source: https://oeis.org/A388652
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

OEIS: `a(1) = 1, a(2) = 2`; for `n > 2`, `a(n)` is the smallest unused positive number that
shares a factor with `a(n-1)` and has at least one prime exponent in its prime factorization that
equals a prime exponent in the prime factorization of `a(n-1)`.
Data (offset 1): `1, 2, 6, 3, 12, 4, 18, 9, 36, 20, 5, 10, 14, 7, 21, 15, 24, 8, 40, 22, ...`
For example `a(7) = 18 = 2 * 3^2` as `a(6) = 4 = 2^2`: they share the factor 2 and both have the
prime exponent 2 (at different primes).

Conjecture (S. R. Shannon, comment in the entry): the sequence is a permutation of the positive
integers.

Formalization. Sharing a factor is `1 < Nat.gcd y (a (n - 1))`; a prime exponent of `x` is
`x.factorization p` for a prime `p` dividing `x`. `a n` is defined by well-founded recursion with
the OEIS indexing: `a n = n` for `n <= 2` (`a 0 = 0` is a dummy value outside the sequence) and
for `n > 2` the least positive `y` different from `a 1, ..., a (n - 1)` with both properties. The
statement says that every positive integer occurs at some index `n >= 1` and that no value occurs
at two different indices `>= 1`.
-/

namespace OMA.S_oeis_a388652

/-- `a 1 = 1`, `a 2 = 2`; for `n > 2`, the least unused positive integer that shares a factor
with `a (n - 1)` and has a prime exponent equal to a prime exponent of `a (n - 1)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if _h : n ≤ 2 then n
  else sInf {y : ℕ | 0 < y ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ y) ∧
    1 < Nat.gcd y (a (n - 1)) ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ a (n - 1) ∧ q ∣ y ∧
      (a (n - 1)).factorization p = y.factorization q}
termination_by n
decreasing_by
  all_goals first
    | exact i.isLt
    | omega

/-- The sequence `a 1, a 2, ...` is a permutation of the positive integers. -/
theorem main : (∀ m : ℕ, 0 < m → ∃ n, 0 < n ∧ a n = m) ∧
    ∀ i j : ℕ, 0 < i → 0 < j → a i = a j → i = j := by sorry

end OMA.S_oeis_a388652
