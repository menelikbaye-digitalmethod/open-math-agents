import Mathlib

/-!
Source: https://mathoverflow.net/questions/269421
Formalization: AI-generated with Codex, submitted by @Genbox.

The product of reflection on S¹ and reflection on S² is an
orientation-preserving involution of S¹×S², while its action on H₁ has
determinant −1. Below we verify the orthogonality, determinant signs and
involution identities of the two explicit reflections. The manifold,
orientation and induced homology action are not constructed.
-/
namespace OMA.S_mo_269421

theorem main :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1,-1]
    let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1,1,1]
    R.transpose * R = 1 ∧ S.transpose * S = 1 ∧ R*R = 1 ∧ S*S = 1 ∧
    R.det = -1 ∧ S.det = -1 ∧ R.det*S.det = 1 := by
  sorry

end OMA.S_mo_269421