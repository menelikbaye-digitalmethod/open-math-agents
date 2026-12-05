import Mathlib

/-!
# A228561: Determinant of the n X n matrix with (i,j)-entry equal to 1 or 0 according as i + j and 4*(i + j)^2 + 1 are both prime or not.

Source: https://oeis.org/A228561
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228561 (Zhi-Wei Sun, Aug 25 2013): Conjecture: a(n) is
nonzero for each n > 28.

Conventions:
* The sequence has offset 1 (data 1, -1, -1, 0, 1, -1, -1, 0, 1, -1, -1, 1, ...).
* The matrix has rows and columns indexed by `Fin n`; the index i of the OEIS name (from 1 to n)
  is `i.val + 1`. The entries are integers and the determinant is `Matrix.det`.
-/

namespace OMA.S_oeis_a228561

/-- A228561: the determinant of the matrix in the OEIS name. -/
noncomputable def a (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of (fun i j : Fin (n) =>
    if (i.val + 1 + (j.val + 1)).Prime ∧ (4 * (i.val + 1 + (j.val + 1)) ^ 2 + 1).Prime
      then (1 : ℤ) else 0))

/-- The conjecture recorded in A228561. -/
theorem main : ∀ n : ℕ, 28 < n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a228561
