import Mathlib

/-!
# OEIS A356491: the permanent of the symmetric Toeplitz matrix of the first `n` primes

Source: https://oeis.org/A356491
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the permanent of a symmetric Toeplitz matrix `M(n)` whose first row consists of
`prime(1), prime(2), …, prime(n)` (offset 0: `1, 2, 13, 184, 4745, 215442, …`; `M(0)` is the empty matrix and
`a(0) = 1`). The entry states the conjecture: `a(n)` is prime only for `n = 1` and `2`.

Conventions:
* `M(n)` is the `n × n` matrix with entries `M(n)_{i,j} = prime(|i - j| + 1)`, i.e. the
  `|i - j|`-th prime counting from `Nat.nth Nat.Prime 0 = 2`; entries are taken in `ℤ`.
* The permanent is Mathlib's `Matrix.permanent`; it is a positive integer. The conjecture says that
  it is prime exactly for `n ∈ {1, 2}` (it is prime for these: `2`, `13`).
-/

namespace OMA.S_oeis_a356491

/-- The symmetric Toeplitz matrix whose first row is `prime(1), …, prime(n)`. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (Nat.nth Nat.Prime (Int.natAbs ((i : ℤ) - j)) : ℤ)

/-- The conjecture stated in the entry: the permanent of `M(n)` is prime iff `n ∈ {1, 2}`. -/
theorem main : ∀ n : ℕ, (M n).permanent.natAbs.Prime ↔ n = 1 ∨ n = 2 := by
  sorry

end OMA.S_oeis_a356491
