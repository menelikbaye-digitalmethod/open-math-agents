import Mathlib

/-!
# Decomposition of a determinant of a symmetric matrix of quadrics

Source: https://mathoverflow.net/q/437415
Credit: Sudharsan Rajendiran

The question: let M be a 4x4 symmetric matrix whose entries are homogeneous polynomials of
degree 2 in 3 variables, with a zero diagonal entry m_{1,1} = 0. Does det(M) decompose as
det(M) = A^2 + B C with A a nonzero homogeneous polynomial of degree 4 and B, C nonconstant
homogeneous polynomials? The asker states no conjectured answer; we state the affirmative claim as asked,
for every such M.

Conventions: the base field is not specified in the question; we work over the complex numbers
(the algebraic-geometry setting of the question). Polynomials are `MvPolynomial (Fin 3) ℂ`.
Indices are `Fin 4`, and the vanishing diagonal entry is taken at `(0, 0)`; this is no loss of
generality, since a simultaneous permutation of rows and columns preserves symmetry, the
entry degrees and the determinant (the question itself mixes 0- and 1-based indices).
Entries may be the zero polynomial (as m_{1,1} is). Nonconstant homogeneous means nonzero and
homogeneous of some positive degree.
-/

namespace OMA.S_mo_437415

/-- Polynomials in 3 variables over ℂ. -/
abbrev P : Type := MvPolynomial (Fin 3) ℂ

theorem main :
    ∀ M : Matrix (Fin 4) (Fin 4) P, M.IsSymm → (∀ i j, (M i j).IsHomogeneous 2) → M 0 0 = 0 →
      ∃ A B C : P, A ≠ 0 ∧ A.IsHomogeneous 4 ∧
        B ≠ 0 ∧ (∃ d : ℕ, 0 < d ∧ B.IsHomogeneous d) ∧
        C ≠ 0 ∧ (∃ e : ℕ, 0 < e ∧ C.IsHomogeneous e) ∧
        M.det = A ^ 2 + B * C := by
  sorry

end OMA.S_mo_437415
