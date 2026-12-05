import Mathlib

/-!
# A228615: Determinant of the n X n matrix with (i,j)-entry equal to 1 or 0 according as 2*(i + j) - 1 and 2*(i + j) + 1 are twin primes or not.

Source: https://oeis.org/A228615
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228615 (Zhi-Wei Sun, Aug 27 2013): Conjecture: a(n) is
nonzero for any n > 35.

Conventions:
* The sequence has offset 1 (data 1, -1, -1, -1, 0, 0, -1, 1, 1, 1, -1, 0, ...).
* The matrix has rows and columns indexed by `Fin n`; the index i of the OEIS name (from 1 to n)
  is `i.val + 1`. The entries are integers and the determinant is `Matrix.det`.
-/

namespace OMA.S_oeis_a228615

/-- A228615: the determinant of the matrix in the OEIS name. -/
noncomputable def a (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of (fun i j : Fin (n) =>
    if (2 * (i.val + 1 + (j.val + 1)) - 1).Prime ∧ (2 * (i.val + 1 + (j.val + 1)) + 1).Prime
      then (1 : ℤ) else 0))

/-- The conjecture recorded in A228615. -/
theorem main : ∀ n : ℕ, 35 < n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a228615
