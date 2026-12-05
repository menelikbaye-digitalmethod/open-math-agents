import Mathlib

/-!
# A158793: `T(n,1) = A113682(n-1)`

Source: https://oeis.org/A158793 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

A158793 is the triangle `T(n,m)` (`0 ≤ m ≤ n`) of the matrix product of A130595 and A092392, both read
as infinite lower triangular arrays. A130595 is the inverse of Pascal's triangle,
`A130595(n,k) = (-1)^(n-k) * binomial(n,k)`, and A092392 is `A092392(n,k) = binomial(2n-k, n)` for
`0 ≤ k ≤ n` (and `0` above the diagonal). So `T(n,m) = Sum_{k=0..n} A130595(n,k) * A092392(k,m)`.
Data (rows `n = 0, 1, 2, ...`): `1; 1, 1; 3, 1, 1; 7, 4, 1, 1; 19, 9, 5, 1, 1; 51, 26, 11, 6, 1, 1; ...`.

A113682 (data `1, 1, 4, 9, 26, 70, 197, 553, ...`) is the expansion of
`2/(sqrt(1-2x-3x^2) * (1+x+sqrt(1-2x-3x^2)))`; we use the entry's formula
`a(n) = Sum_{k=0..n} binomial(n+1,k+1) * binomial(k,n-k)` (Paul Barry) as the definition.

Conjecture (R. J. Mathar, Oct 06 2009): `T(n,1) = A113682(n-1)` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a158793

/-- A130595: the inverse of Pascal's triangle, `(-1)^(n-k) * binomial(n,k)` (zero for `k > n`). -/
def A130595 (n k : ℕ) : ℤ := (-1) ^ (n - k) * (n.choose k : ℤ)

/-- A092392 as a lower triangular array: `binomial(2n-k, n)` for `k ≤ n`, else `0`. -/
def A092392 (n k : ℕ) : ℤ := if k ≤ n then ((2 * n - k).choose n : ℤ) else 0

/-- A158793: the matrix product of A130595 and A092392. -/
def T (n m : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), A130595 n k * A092392 k m

/-- A113682 by the formula `a(n) = Sum_{k=0..n} binomial(n+1,k+1) * binomial(k,n-k)`. -/
def A113682 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (((n + 1).choose (k + 1) * k.choose (n - k) : ℕ) : ℤ)

/-- Mathar's conjecture: `T(n,1) = A113682(n-1)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → T n 1 = A113682 (n - 1) := by
  sorry

end OMA.S_oeis_a158793
