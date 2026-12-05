import Mathlib

/-!
# Nonsingular symmetric matrix pencils giving good pairs (2, 4) and (3, 7)

Source: https://arxiv.org/abs/2302.10378, Lemma 3.3 with the matrices M_{2,4} and M_{3,7}
(display (5)) and Example 3.4 (Mumtaz Hussain and Johannes Schleischitz, "The Baker-Schmidt
problem for dual approximation and some classes of functions")

Lemma 3.3 of the paper reduces the Hessian condition (II) for a pair (l, n) to the existence of a
symmetric (n - l) x (n - l) matrix whose entries are 0 or plus/minus one of the formal variables
z_1, ..., z_l and whose determinant does not vanish at any real point z other than 0. The paper
then exhibits such matrices: M_{2,4} = [[z1, z2], [z2, -z1]] for (l, n) = (2, 4), and for
(l, n) = (3, 7) the 4 x 4 matrix M_{3,7} of display (5), whose determinant it states to be
(z1^2 + z2^2)^2 + 4 z3^4. Example 3.4 gives the three quadratic forms g_1, g_2, g_3 on R^4 obtained
from M_{3,7}, for which the matrix of condition (II) is regular for every nonzero s.

What is formalized: both matrices have all the properties required in Lemma 3.3 (symmetry, entries
in {0, +-z_v}, nonvanishing determinant for real z other than 0), the determinant formula of
display (5) (and its 2 x 2 analogue), and the link to Example 3.4: the combination
s_1 g_1 + s_2 g_2 + s_3 g_3 is the quadratic form x -> (1/2) x^T M_{3,7}(s) x, so that its Hessian,
the matrix Lambda of condition (II), is M_{3,7}(s) at every point x.

Modelling notes: variables are indexed from 0, so z 0, z 1, z 2 stand for z_1, z_2, z_3. The
Hessian is expressed through the quadratic form identity rather than through second derivatives.
The metric results of the paper (Theorem 1.1, the Baker-Schmidt problem itself) and the general
implication of Lemma 3.3 are not stated here.
-/

namespace OMA.S_arxiv_2302_10378

/-- The matrix M_{2,4} of the paper, for l = 2 and n = 4. -/
def M24 (z : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![z 0, z 1;
     z 1, -z 0]

/-- The matrix M_{3,7} of display (5) of the paper, for l = 3 and n = 7. -/
def M37 (z : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![z 0, z 1, z 2, -z 2;
     z 1, -z 0, z 2, z 2;
     z 2, z 2, z 0, z 1;
     -z 2, z 2, z 1, -z 0]

/-- The quadratic map g = (g_1, g_2, g_3) from R^4 to R^3 of Example 3.4 of the paper. -/
noncomputable def g (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![(x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2) / 2,
    x 0 * x 1 + x 2 * x 3,
    x 0 * x 2 + x 1 * x 2 + x 1 * x 3 - x 0 * x 3]

theorem main :
    (∀ z : Fin 2 → ℝ,
      (M24 z).IsSymm ∧
      (∀ i j, M24 z i j = 0 ∨ ∃ v, M24 z i j = z v ∨ M24 z i j = -z v) ∧
      (M24 z).det = -(z 0 ^ 2 + z 1 ^ 2) ∧
      (z ≠ 0 → (M24 z).det ≠ 0)) ∧
    (∀ z : Fin 3 → ℝ,
      (M37 z).IsSymm ∧
      (∀ i j, M37 z i j = 0 ∨ ∃ v, M37 z i j = z v ∨ M37 z i j = -z v) ∧
      (M37 z).det = (z 0 ^ 2 + z 1 ^ 2) ^ 2 + 4 * z 2 ^ 4 ∧
      (z ≠ 0 → (M37 z).det ≠ 0)) ∧
    (∀ s : Fin 3 → ℝ, ∀ x : Fin 4 → ℝ,
      ∑ u, s u * g x u = (1 / 2) * (x ⬝ᵥ (M37 s).mulVec x)) := by
  sorry

end OMA.S_arxiv_2302_10378
