import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-!
# Infinite tridiagonal matrices and a special class of totally positive sequences

Source: https://mathoverflow.net/questions/376942
Credit: @yhay81

For a sequence `y = (y₁, y₂, ...)` of positive reals the question considers the infinite
tridiagonal matrix `T(y)` with `1` on the diagonal, `1` on the subdiagonal and `y₁, y₂, ...` on
the superdiagonal (row `i` has `y_i` in column `i + 1`). It calls `T(y)` totally positive when
all leading principal minors `[1, ..., n]`, `n ≥ 1`, are positive, and says that this is
"in fact equivalent to the positivity of all principal minors of the form `[m, ..., n]` with
`m ≤ n`". That equivalence is stated here.

Rows and columns are indexed by `1, 2, 3, ...` (the index `0` of `ℕ` is not used), and
`minor y m k` is the determinant of the `k × k` block of `T(y)` on the rows and columns
`m, m + 1, ..., m + k - 1`, so `[m, ..., n]` is `minor y m (n - m + 1)`.

Not stated here: the rest of the question (about this class of sequences and its links to the
cited work of Yang and Zelevinsky).
-/

namespace OMA.S_mo_376942

/-- The tridiagonal matrix `T(y)`: `1` on the diagonal and the subdiagonal, `y i` in row `i`,
column `i + 1`. -/
def T (y : ℕ → ℝ) : Matrix ℕ ℕ ℝ := fun i j =>
  if i = j then 1 else if i = j + 1 then 1 else if j = i + 1 then y i else 0

/-- The principal minor of `T(y)` on the rows and columns `m, ..., m + k - 1`. -/
noncomputable def minor (y : ℕ → ℝ) (m k : ℕ) : ℝ :=
  ((T y).submatrix (fun i : Fin k => m + (i : ℕ)) (fun i : Fin k => m + (i : ℕ))).det

/-- The leading principal minors `[1, ..., n]` are all positive iff all principal minors
`[m, ..., n]` with `1 ≤ m ≤ n` are positive. -/
theorem main :
    ∀ y : ℕ → ℝ, (∀ i, 1 ≤ i → 0 < y i) →
      ((∀ n, 1 ≤ n → 0 < minor y 1 n) ↔
        ∀ m n, 1 ≤ m → m ≤ n → 0 < minor y m (n - m + 1)) := by
  sorry

end OMA.S_mo_376942
