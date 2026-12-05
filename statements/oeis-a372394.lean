import Mathlib

/-!
# OEIS A372394: determinant of [Jacobi(i^2+5ij+5j^2, 2n+1)] for 1 < i, j < 2n

Source: https://oeis.org/A372394
Credit: Sudharsan Rajendiran

A372394(n) is the determinant of the matrix `[Jacobi(i^2 + 5ij + 5j^2, 2n+1)]_{1<i,j<2n}`, where
`Jacobi(a, m)` denotes the Jacobi symbol `(a/m)` (offset 2). Zhi-Wei Sun conjectured (Apr 29 2024):

(i) if `n ≡ 6, 8 (mod 10)` and `2n + 1` is a sum of two squares, then `a(n) = 0`;

(ii) if `n ≡ 5, 9 (mod 10)`, then `a(n)` is not relatively prime to `2n + 1`.

We state both, for `n ≥ 2`, as a conjunction.

Conventions: the matrix is indexed by `i, j : Fin (2n - 2)`, the entry at `(i, j)` being
`jacobiSym ((i+2)^2 + 5(i+2)(j+2) + 5(j+2)^2) (2n+1)` (so the actual row and column indices
`i + 2, j + 2` run over `2, ..., 2n-1`); `jacobiSym` is Mathlib's Jacobi symbol, and the
determinant is taken over `ℤ`. A sum of two squares means `x^2 + y^2` with natural numbers `x, y`;
not relatively prime to `2n+1` means `Int.gcd (a n) (2n+1) ≠ 1`.
-/

namespace OMA.S_oeis_a372394

/-- A372394(n): the determinant of `[Jacobi(i^2 + 5ij + 5j^2, 2n+1)]_{2 ≤ i, j ≤ 2n-1}`. -/
def a (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin (2 * n - 2) =>
    jacobiSym (((i : ℤ) + 2) ^ 2 + 5 * ((i : ℤ) + 2) * ((j : ℤ) + 2) + 5 * ((j : ℤ) + 2) ^ 2)
      (2 * n + 1))

/-- Sun's conjecture, parts (i) and (ii). -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → (n % 10 = 6 ∨ n % 10 = 8) → (∃ x y : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2) →
      a n = 0) ∧
    (∀ n : ℕ, 2 ≤ n → (n % 10 = 5 ∨ n % 10 = 9) → Int.gcd (a n) (2 * n + 1) ≠ 1) := by
  sorry

end OMA.S_oeis_a372394
