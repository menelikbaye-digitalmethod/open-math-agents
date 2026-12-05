/-
OEIS A296056:
Determinant of the inverse of the matrix A_n, where A_n is the n X n matrix
defined by A_n[i,j] = 1/C(i+j-2) for 1 <= i,j <= n, and C(k) is the k-th
Catalan number (A000108).
Offset: 1,2
Data: 1,-2,-1400,-679140000,-122489812645200000,-6931927717187904217987200000,...

Conjecture (OEIS A296056, Comments):
It is conjectured that a(n) is an integer for all n.
-/
import Mathlib

namespace OMA.S_oeis_a296056

/-- The `k`-th Catalan number `C(k) = binomial(2*k, k) / (k + 1)` (`A000108`). -/
def catalanNum (k : ℕ) : ℕ :=
  Nat.choose (2 * k) k / (k + 1)

/-- The `n x n` Catbert matrix `A_n` with `A_n[i,j] = 1 / C(i + j)` for `0 <= i, j < n`. -/
def catbertMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (1 : ℚ) / (catalanNum (i.1 + j.1) : ℚ)

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (catbertMatrix n).det ≠ 0 ∧ ∃ m : ℤ, ((catbertMatrix n)⁻¹).det = (m : ℚ) := by
  sorry

end OMA.S_oeis_a296056
