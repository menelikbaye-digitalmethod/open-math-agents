import Mathlib

/-!
# Lattice orthogonal complement

Source: https://mathoverflow.net/questions/194000
Credit: @xor2k

The question (MathOverflow 194000, tag lattices) reads:
  Let A in Z^{m x n} (m < n) be a matrix with orthogonal rows. Further assume that the gcd of
  the coefficients in each row of A is 1.
  Consider ker A meet Z^n = {x in Z^n : Ax = 0}. How is det(ker A meet Z^n) related to A? I tried
  a few small examples and it seems that det(ker A meet Z^n) * det(A Z^n) = sqrt(det(A A^T)).
  Is this generally true?
  (det(A Z^n) is the determinant of A Z^n = im A meet Z^m, an m-dimensional sublattice in Z^m)

What is stated: the identity the asker conjectures, under exactly the hypotheses of the post
(m < n, the rows of A pairwise orthogonal, the gcd of the entries of each row equal to 1).

Reading choices.
* det of a lattice L of rank k in R^n is its covolume in the subspace it spans, that is
  sqrt(det(G)) where G is the Gram matrix (b_i . b_j) of any Z-basis b of L. The lattice
  ker A meet Z^n is the integer kernel of A, here `LinearMap.ker A.mulVecLin`, and the statement
  quantifies over every Z-basis `b` of it (indexed by any finite type).
* det(A Z^n) is the covolume of the full-rank sublattice A Z^n of Z^m, which equals its index
  [Z^m : A Z^n]; here `(LinearMap.range A.mulVecLin).toAddSubgroup.index`. The parenthetical
  formula im A meet Z^m of the post is read as the lattice A Z^n itself, as the words an
  m-dimensional sublattice in Z^m indicate.
* The gcd of a row is `Finset.univ.gcd (A i)` in Z (normalized, so nonnegative).
-/

namespace OMA.S_mo_194000

theorem main :
    ∀ (m n : ℕ), m < n → ∀ (A : Matrix (Fin m) (Fin n) ℤ),
    (∀ i j, i ≠ j → A i ⬝ᵥ A j = 0) →
    (∀ i, Finset.univ.gcd (A i) = 1) →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ (LinearMap.ker A.mulVecLin)),
    Real.sqrt ((Matrix.of fun i j => (b i : Fin n → ℤ) ⬝ᵥ (b j : Fin n → ℤ)).det : ℝ) *
        ((LinearMap.range A.mulVecLin).toAddSubgroup.index : ℝ) =
      Real.sqrt ((A * A.transpose).det : ℝ) := by
  sorry

end OMA.S_mo_194000
