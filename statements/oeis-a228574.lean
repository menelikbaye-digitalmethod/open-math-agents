import Mathlib

/-!
# A228574: Determinant of the 2*n X 2*n matrix with (i,j)-entry equal to 1 or 0 according as i + j is a prime congruent to 1 mod 4 or not.

Source: https://oeis.org/A228574
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228574 (Zhi-Wei Sun, Aug 25 2013): Conjecture:
a(2*n-1) = 0 for all n > 0, and a(2*n) is nonzero when n > 9.

Conventions:
* The sequence has offset 1 (data 0, 1, 0, 1, 0, 16, 0, 1, 0, 1, 0, 6561, ...).
* The matrix has rows and columns indexed by `Fin n`; the index i of the OEIS name (from 1 to n)
  is `i.val + 1`. The entries are integers and the determinant is `Matrix.det`.
-/

namespace OMA.S_oeis_a228574

/-- A228574: the determinant of the matrix in the OEIS name. -/
noncomputable def a (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of (fun i j : Fin (2 * n) =>
    if (i.val + 1 + (j.val + 1)).Prime ∧ (i.val + 1 + (j.val + 1)) % 4 = 1
      then (1 : ℤ) else 0))

/-- The conjecture recorded in A228574. -/
theorem main : (∀ n : ℕ, 0 < n → a (2 * n - 1) = 0) ∧ ∀ n : ℕ, 9 < n → a (2 * n) ≠ 0 := by
  sorry

end OMA.S_oeis_a228574
