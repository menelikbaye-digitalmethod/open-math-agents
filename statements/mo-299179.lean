import Mathlib

/-!
# Full-rank factorization property of integer-valued matrices

Source: https://mathoverflow.net/questions/299179/full-rank-factorization-property-of-integer-valued-matrices
Credit: @xor2k

The question (MathOverflow 299179) reads, in the parts that pose the claim:
  Write A in S^{n x n}(r) to mean that A is an n x n matrix of rank r with entries in S, with the
  rank understood in the sense of minors. [...]
  Let us say that a matrix A in S^{n x n}(r) has the full-rank factorization property (FRFP) over S
  if A can represented as the product XY of matrices X in S^{n x r} and Y in S^{r x n}. [...]
  The case r >= 2 seems quite a bit more complicated in general; in what follows, let us indeed
  assume r >= 2. [...]
  However, I have not been able to find a matrix A in Z^{n x n}(r) which does not have the FRFP
  over Z.
  So, a question is: Does such a matrix exist?

What is stated: `main` is the existence claim of the question, a square integer matrix of rank
r >= 2 that is not a product X * Y of an integer n x r matrix X and an integer r x n matrix Y.
The second, open-ended question of the post (good necessary and/or sufficient conditions on S) is
not stated, since it asks for a characterization without a candidate.

Reading choices:
* The rank in the sense of minors of an integer matrix (the largest size of a nonzero minor) is
  expressed as the rank of the same matrix viewed over the rationals; for a matrix over an
  integral domain these two numbers agree (a minor is nonzero over Z iff it is nonzero over Q, and
  over a field the determinantal rank is the rank).
* Matrices are indexed by `Fin n` and `Fin r`.

Where it is settled: the page had no answers in the MathOverflow data dump of April 2024; later
answers and edits were not seen.
-/

namespace OMA.S_mo_299179

/-- The full-rank factorization property over the integers for an n x n integer matrix of
rank r: it is the product of an n x r and an r x n integer matrix. -/
def HasFRFP (n r : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ X : Matrix (Fin n) (Fin r) ℤ, ∃ Y : Matrix (Fin r) (Fin n) ℤ, A = X * Y

/-- There is an integer n x n matrix of rank r >= 2 without the full-rank factorization
property over the integers. -/
theorem main : ∃ n r : ℕ, 2 ≤ r ∧ ∃ A : Matrix (Fin n) (Fin n) ℤ,
    (A.map (Int.cast : ℤ → ℚ)).rank = r ∧ ¬ HasFRFP n r A := by
  sorry

end OMA.S_mo_299179
