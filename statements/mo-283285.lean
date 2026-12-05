import Mathlib

/-!
# Can the individual block spectra determine the largest eigenvalue?

MathOverflow 283285 asks about the eigenvalues of the block matrix with rows
(A, B) and (-B, C), given the eigenvalues of its tridiagonal Toeplitz blocks.
The question allows the additional assumption that the blocks commute.

The statement asks for a counterexample to exact determination, even for
real blocks, invertible A, and pairwise commutation in both triples.
A and B are held fixed. Equality of the characteristic determinants for all
real arguments means the two choices for C have the same characteristic
polynomial, including algebraic multiplicities. The largest real eigenvalues
of the resulting block matrices are required to exist and to be different.

Source: https://mathoverflow.net/questions/283285
Credit: @ThomasMWWalker
-/

namespace OMA.S_mo_283285

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def TridiagonalToeplitz {n : ℕ} (M : Square n) : Prop :=
  ∃ d u l : ℝ, ∀ i j, M i j =
    if i = j then d else if j.val = i.val + 1 then u
    else if i.val = j.val + 1 then l else 0

def block {n : ℕ} (A B C : Square n) : Square (n + n) :=
  (Matrix.fromBlocks A B (-B) C).reindex finSumFinEquiv finSumFinEquiv

noncomputable def detAt {n : ℕ} (M : Square n) (x : ℝ) : ℝ :=
  (x • (1 : Square n) - M).det

theorem main : ∃ (n : ℕ) (A B C D : Square n) (s t : ℝ),
    TridiagonalToeplitz A ∧ TridiagonalToeplitz B ∧
    TridiagonalToeplitz C ∧ TridiagonalToeplitz D ∧ A.det ≠ 0 ∧
    Commute A B ∧ Commute A C ∧ Commute B C ∧ Commute A D ∧ Commute B D ∧
    (∀ x, detAt C x = detAt D x) ∧
    IsGreatest {x | detAt (block A B C) x = 0} s ∧
    IsGreatest {x | detAt (block A B D) x = 0} t ∧ s ≠ t := by
  sorry

end OMA.S_mo_283285
