import Mathlib

/-!
# A392131: permanent over determinant of the Pell circulant tends to 1

Source: https://oeis.org/A392131
Credit: @marcusbuffett

`a(n)` (A392131) is the determinant, and A392132(n) the permanent, of the `n × n` circulant
matrix whose rows are formed by successively rotating the vector
`(P(0), P(1), ..., P(n-1))` right, where `P` is the Pell sequence A000129. The entry's example
`a(4) = 640` has first row `[5, 0, 1, 2]`, that is `P(n-1), P(0), ..., P(n-2)`; with Mathlib's
convention `circulant v i j = v (i - j)` this is `v k = P(n-1-k)`.

Conjecture (entry comment): `lim_{n → ∞} A392132(n)/a(n) = 1`.
-/

namespace OMA.S_oeis_a392131

/-- The Pell numbers A000129. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

/-- The `n × n` Pell circulant matrix of the entry. -/
noncomputable def C (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.circulant (fun k : Fin n => (pell (n - 1 - k.val) : ℝ))

/-- A392131: the determinant. -/
noncomputable def a (n : ℕ) : ℝ := Matrix.det (C n)

/-- A392132: the permanent. -/
noncomputable def A392132 (n : ℕ) : ℝ := Matrix.permanent (C n)

theorem main : Filter.Tendsto (fun n => A392132 n / a n) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a392131
