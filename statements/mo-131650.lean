import Mathlib

/-!
# Eigenvalues of row permutations of a real matrix

Source: https://mathoverflow.net/questions/131650
Problem posted on MathOverflow (CC BY-SA 3.0).

For a real n × n matrix M, take the n! matrices obtained by permuting the rows of M and let
c(M) be the total number of pairs of non-real eigenvalues of these matrices, counted with
multiplicity. The question observes experimentally that max c(M) = 36 for n = 4 and asks for a
proof of two assertions:

* 36 is the maximal possible value of c(M) for real 4 × 4 matrices;
* (Conjecture) if c(M) = 36, then swapping two rows of M changes the number of real
  eigenvalues by 2.

An answer on the thread proves both: a row swap negates the determinant, and a real 4 × 4 matrix
with negative determinant has a positive and a negative real eigenvalue, so of each pair of
permutations differing by a swap one has at most one pair of non-real eigenvalues. That answer
also exhibits a matrix with c(M) = 36; that example is not formalized here.

Eigenvalues are the roots, with multiplicity, of the characteristic polynomial of M viewed as a
complex matrix.
-/

namespace OMA.S_mo_131650

/-- The eigenvalues of a real square matrix in `ℂ`, with multiplicity. -/
noncomputable def eigs {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Multiset ℂ :=
  (M.map (algebraMap ℝ ℂ)).charpoly.roots

/-- The number of real eigenvalues, with multiplicity. -/
noncomputable def realCount {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ((eigs M).filter (fun z => z.im = 0)).card

/-- The number of non-real eigenvalues, with multiplicity. -/
noncomputable def nonrealCount {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ((eigs M).filter (fun z => z.im ≠ 0)).card

/-- `c(M)`: the number of pairs of non-real eigenvalues over all `n!` row permutations of `M`. -/
noncomputable def c {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), nonrealCount (M.submatrix σ id) / 2

/-- For real 4 × 4 matrices, `c(M) ≤ 36`, and if `c(M) = 36` then swapping any two rows of `M`
changes the number of real eigenvalues by exactly 2. -/
theorem main :
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, c M ≤ 36) ∧
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, c M = 36 → ∀ i j : Fin 4, i ≠ j →
      ((realCount M : ℤ) - realCount (M.submatrix (Equiv.swap i j) id)).natAbs = 2) := by
  sorry

end OMA.S_mo_131650
