import Mathlib

/-!
# A228548: Determinant of the n X n matrix with (i,j)-entry equal to A008683(i+j-1) for all i,j = 1..n.

Source: https://oeis.org/A228548
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228548 (Zhi-Wei Sun, Aug 25 2013), first sentence:
Conjecture: a(n) is always nonzero.

Conventions:
* The sequence has offset 1 (data 1, -2, 3, 3, -7, -5, 12, -19, -52, -52, -20, 73, ...).
* The n X n matrix is indexed by `Fin n` (i, j = 0..n-1 stand for i+1, j+1), so the entry
  A008683(i+j-1) becomes the Moebius value `ArithmeticFunction.moebius (i + j + 1)` in `ℤ`; the
  determinant is `Matrix.det`. The range is n >= 1 (the offset).
* Only the first sentence is formalized (the growth statement is asymptotic).
-/

namespace OMA.S_oeis_a228548

/-- The conjecture recorded in A228548. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (Matrix.of fun i j : Fin n => ArithmeticFunction.moebius (i.val + j.val + 1)).det ≠ 0 := by
  sorry

end OMA.S_oeis_a228548
