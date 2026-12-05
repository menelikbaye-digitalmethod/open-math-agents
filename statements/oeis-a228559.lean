import Mathlib

/-!
# A228559: Determinant of the n X n matrix with (i,j)-entry equal to 1 or 0 according as i + j is a Sophie Germain prime or not.

Source: https://oeis.org/A228559
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A228559 (Zhi-Wei Sun, Aug 25 2013): Conjecture: a(n) is
nonzero if n is greater than 55 and not congruent to 5 modulo 6.

Conventions:
* The sequence has offset 1 (data 1, -1, -1, 1, 0, -1, -1, 1, 1, -1, 0, 1, ...).
* A Sophie Germain prime is a prime p with 2p + 1 prime (predicate `SG`). The n X n matrix is
  indexed by `Fin n` (i, j = 0..n-1 stand for i+1, j+1), so the entry is 1 when (i+1) + (j+1) is a
  Sophie Germain prime and 0 otherwise (as an integer matrix, with the classical decidability of
  the predicate); the determinant is `Matrix.det`.
-/

namespace OMA.S_oeis_a228559

/-- p is a Sophie Germain prime. -/
def SG (p : ℕ) : Prop := p.Prime ∧ (2 * p + 1).Prime

open Classical in
/-- The matrix of A228559. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if SG (i.val + 1 + (j.val + 1)) then 1 else 0

/-- The conjecture recorded in A228559. -/
theorem main : ∀ n : ℕ, 55 < n → n % 6 ≠ 5 → (M n).det ≠ 0 := by
  sorry

end OMA.S_oeis_a228559
