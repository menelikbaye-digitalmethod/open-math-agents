import Mathlib

/-!
# OEIS A392132: permanents of Pell circulant matrices

Source: https://oeis.org/A392132

Credit: @max-otc

Claim: a(n) is the permanent of the n x n circulant matrix whose rows are successive right rotations of (P(0), ..., P(n-1)), where P is the Pell sequence. The conjecture is lim a(n)/A392131(n) = 1, where A392131(n) is the determinant of the same matrix.
Conventions: offset 0, with the empty matrix at n = 0 having permanent and determinant 1. Entry (i,j) is P((j - i) mod n). The ratio is taken in ℝ, and only large n matter for the limit.
-/

namespace OMA.S_oeis_a392132

/-- Pell numbers A000129. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n+2) => 2 * pell (n+1) + pell n

/-- The n x n circulant matrix with rows successively rotated right. -/
def circ (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (pell (((j : ℕ) + n - (i : ℕ)) % n) : ℤ)

/-- A392132: permanent of the circulant matrix. -/
def a (n : ℕ) : ℤ := Matrix.permanent (circ n)

/-- A392131: determinant of the circulant matrix. -/
def d (n : ℕ) : ℤ := Matrix.det (circ n)

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (d n : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a392132
