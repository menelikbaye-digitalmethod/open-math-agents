import Mathlib

/-!
# A228638: Determinant of the n X n matrix with (i,j)-entry equal to 1 or 0 according as |i-j| is prime or not.

Source: https://oeis.org/A228638
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228638 (Zhi-Wei Sun, Aug 28 2013): Conjecture: a(n) is
nonzero for any n > 3.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 1, 2, -5, 12, -28, 32, -36, -44, -51, ...).
* The matrix has rows and columns indexed by `Fin n`; the index i of the OEIS name (from 1 to n)
  is `i.val + 1`. The entries are integers and the determinant is `Matrix.det`.
-/

namespace OMA.S_oeis_a228638

/-- A228638: the determinant of the matrix in the OEIS name. -/
noncomputable def a (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of (fun i j : Fin (n) =>
    if (Int.natAbs ((i.val : ℤ) - (j.val : ℤ))).Prime then (1 : ℤ) else 0))

/-- The conjecture recorded in A228638. -/
theorem main : ∀ n : ℕ, 3 < n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a228638
