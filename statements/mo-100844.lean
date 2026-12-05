import Mathlib

/-!
# Pfaffian invariance under an elementary shear

The question asks about invariants of the action M ↦ BMBᵀ on 4×4 skew
matrices. Here B is the elementary shear adding t times the second row to
the first. It has determinant 1, and the 4×4 Pfaffian af-be+cd is preserved
for every integral skew-symmetric matrix with entries a,b,c,d,e,f.

Source: https://mathoverflow.net/questions/100844
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_100844

def skew (a b c d e f : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,a,b,c; -a,0,d,e; -b,-d,0,f; -c,-e,-f,0]

def pf (M : Matrix (Fin 4) (Fin 4) ℤ) : ℤ :=
  M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

theorem main : ∀ a b c d e f t : ℤ,
    let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.transvection 0 1 t
    B.det = 1 ∧ pf (B * skew a b c d e f * B.transpose) = pf (skew a b c d e f) := by sorry

end OMA.S_mo_100844