import Mathlib

namespace OMA.S_mo_440464

abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev Arrows := Fin 3 → (Fin 3 → ℝ)

def columns (A : M) : Arrows := fun j i => A i j

def totalSq (v : Arrows) : ℝ := ∑ j, ∑ i, (v j i) ^ 2

def Projective (A B : M) : Prop := ∃ c : ℝ, c ≠ 0 ∧ B = c • A

def shifted (A : M) (t : ℝ) (j : Fin 3) : Fin 3 → ℝ :=
  Pi.single j t - columns A j

/--
# Visualisation of general 3×3 matrices

Source: https://mathoverflow.net/questions/440464

A nonzero matrix is represented projectively by its three labelled column
arrows in real 3-space.  Normalizing their total squared length puts the
picture on a unit sphere in the nine coordinates.  The displayed identities
also make the determinant and characteristic polynomial (hence eigenvalues)
readable from the arrows: determinants are scalar triple products, and the
same formula applied to `t e_j - A e_j` gives the characteristic polynomial.
-/
theorem main :
    (∀ A : M, A ≠ 0 → ∃ B : M, Projective A B ∧ totalSq (columns B) = 1) ∧
    (∀ v : Arrows, totalSq v = 1 → ∃ B : M, B ≠ 0 ∧ columns B = v) ∧
    (∀ B C : M, totalSq (columns B) = 1 → totalSq (columns C) = 1 →
      (Projective B C ↔ columns C = columns B ∨ columns C = -columns B)) ∧
    (∀ (A : M) (x : Fin 3 → ℝ), A.mulVec x = ∑ j, x j • columns A j) ∧
    (∀ A : M, A.det =
      dotProduct (columns A 0)
        (crossProduct (columns A 1) (columns A 2))) ∧
    (∀ (A : M) (t : ℝ), A.charpoly.eval t =
      dotProduct (shifted A t 0)
        (crossProduct (shifted A t 1) (shifted A t 2))) := by
  sorry

end OMA.S_mo_440464
