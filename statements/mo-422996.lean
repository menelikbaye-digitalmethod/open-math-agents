import Mathlib

/-!
# Decomposition of a 4D rotation into a particular sequence of simple rotations

Source: https://mathoverflow.net/questions/422996
Credit: @xor2k

The question text was taken from the catalogue copy of the post (dump ending April 2024). No
answers were contained in that copy, and later answers were not available. The posing sentences
read:
  To describe the Givens decomposition in $4D$, let us fix an orthogonal set of coordinates
  $x,y,z,w$. [...] where $T_{ij}$ is a rotation which only rotates the plane spanned by the
  coordinates $i$ and $j$, leaving the vectors orthogonal to this plane invariant.
  The question I am interested in is whether a decomposition of the form
  $T = T_{xz}T_{yw}T_{xw}T_{yz}T_{xy}T_{zw}$ exists.
The surrounding text asks this for an arbitrary element $T \in SO(4)$.

What is stated: every T in SO(4) is the matrix product
  T = R_xz(t₁) R_yw(t₂) R_xw(t₃) R_yz(t₄) R_xy(t₅) R_zw(t₆)
for some real angles t₁, ..., t₆, in exactly the order of the post.

Reading choices:
* SO(4) is `Matrix.specialOrthogonalGroup (Fin 4) ℝ` (real 4 x 4 matrices with T Tᵀ = 1 and
  det T = 1); the coordinates x, y, z, w are the indices 0, 1, 2, 3.
* T_ij is the rotation by an arbitrary angle t of the coordinate plane spanned by e_i and e_j
  that fixes the orthogonal complement: `rot i j t` below sends e_i to cos t e_i + sin t e_j and
  e_j to - sin t e_i + cos t e_j. Every rotation of SO(4) that fixes the complement of that
  plane pointwise is of this form, so the existence of angles is exactly the existence of the
  six simple rotations. The sign convention of the angle is immaterial since t ranges over ℝ.
* The product is the usual matrix product (composition of linear maps acting on column
  vectors), written in the order of the post.

Disclosure: no answers were available in the source copy, so it is not known whether an answer
on the page already settles the question.
-/

namespace OMA.S_mo_422996

open Real

/-- The rotation by the angle t in the coordinate plane spanned by e_i and e_j (i ≠ j),
fixing the other coordinate vectors. -/
noncomputable def rot (i j : Fin 4) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    if a = i ∧ b = i then cos t
    else if a = j ∧ b = j then cos t
    else if a = i ∧ b = j then -sin t
    else if a = j ∧ b = i then sin t
    else if a = b then 1 else 0

/-- Every element of SO(4) is T_xz T_yw T_xw T_yz T_xy T_zw with x, y, z, w = 0, 1, 2, 3. -/
theorem main : ∀ T ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
    ∃ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ,
      T = rot 0 2 t₁ * rot 1 3 t₂ * rot 0 3 t₃ * rot 1 2 t₄ * rot 0 1 t₅ * rot 2 3 t₆ := by
  sorry

end OMA.S_mo_422996
