import Mathlib

/-!
# The q-intersection matrix of n + 1 points on a line has determinant [n + 1]_{q^2}

Source: https://arxiv.org/abs/2407.06008, Appendix A.1, Points on a line (Jens Niklas Eberhardt and
Carl Mautner, 'An Intersection Matrix for Affine Hyperplane Arrangements')

The arrangement of n + 1 distinct points on the real line has n bounded regions A_1, ..., A_n,
the open intervals between consecutive points. Its q-intersection matrix S_q is the n x n matrix
over the integer polynomials in q with entry (-q)^d(A, B) h(q^2), where d(A, B) is the number of
points separating A and B and h is the h-polynomial of the intersection of the closures: the
diagonal entries are 1 + q^2, the entries for adjacent regions are -q, and all other entries are
0. The paper records that det S_q = [n + 1]_{q^2} = 1 + q^2 + ... + q^(2n), the quantum integer
in q^2.

Modelling notes: q is the variable `Polynomial.X` of `Polynomial ℤ`, and the matrix is written
out explicitly with regions indexed by `Fin n`. For n = 0 the matrix is empty with determinant
1 = [1]_{q^2}, so the identity is stated for all n. This is the instance of the paper's
conjectural determinant formula for q-intersection matrices (Conjecture 1.7) for the uniform
matroid U_{1,n+1}; the conjecture itself is not what is stated here.
-/

namespace OMA.S_arxiv_2407_06008

open Polynomial

/-- The q-intersection matrix of the arrangement of n + 1 points on a line: 1 + q^2 on the
diagonal, -q for adjacent bounded regions, 0 elsewhere. -/
noncomputable def qIntersectionMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
  Matrix.of fun i j =>
    if i = j then 1 + X ^ 2
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -X
    else 0

theorem main : ∀ n : ℕ,
    (qIntersectionMatrix n).det = ∑ k ∈ Finset.range (n + 1), (X : Polynomial ℤ) ^ (2 * k) := by
  sorry

end OMA.S_arxiv_2407_06008
