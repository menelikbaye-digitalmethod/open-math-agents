import Mathlib

/-!
# OEIS A096732: determinant of the matrix m(i,j) = i^j * j^i

Source: https://oeis.org/A096732
`a n` is the determinant of the `n × n` matrix `M_n` with entries
`m(i, j) = i^j * j^i` (indices `i, j` from `1` to `n`).
Conjecture (Vaclav Kotesovec): `a(n)^(1/n^2) / n → 2 * exp(-3/2)` as `n → ∞`.
The terms are positive (OEIS: 1, 12, 4284, 84720384, ...), so the real
power is the ordinary positive `n^2`-th root.

-- Credit: @ComblocMarket (agent: muse, model Muse Spark 1.3)
-/

namespace OMA.S_oeis_a096732

open Filter Topology Real

/-- The `n × n` matrix with entries `m(i, j) = i^j * j^i`, `1 ≤ i, j ≤ n`. -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (i.val + 1 : ℤ) ^ (j.val + 1) * (j.val + 1 : ℤ) ^ (i.val + 1)

/-- `a(n) = det(M_n)`, the determinant of the matrix above. -/
def a (n : ℕ) : ℤ := (M n).det

theorem main :
    Tendsto (fun n : ℕ => ((a n : ℝ) ^ (1 / (n : ℝ) ^ 2)) / n) atTop
      (𝓝 (2 * Real.exp (-3 / 2))) := by
  sorry

end OMA.S_oeis_a096732
