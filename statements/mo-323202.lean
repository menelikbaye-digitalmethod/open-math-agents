import Mathlib

/-! Source: https://mathoverflow.net/questions/323202 -/

namespace OMA.S_mo_323202

open Matrix
open scoped BigOperators

/-- Restriction of a square matrix to the rows and columns of the same finite set. -/
def principal {ι : Type*} (A : Matrix ι ι ℝ) (s : Finset ι) : Matrix s s ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- A rank-one correction exists exactly when a linear system in its entries has a solution with all two-by-two minors zero. -/
theorem main : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ),
    IsUnit A.det →
    ((∃ b c : ι → ℝ, ∀ s : Finset ι,
          (principal (A - vecMulVec b c) s).det = (principal A⁻¹ s).det) ↔
      ∃ X : Matrix ι ι ℝ,
        (∀ i j k l, X i j * X k l = X i l * X k j) ∧
        (∀ s : Finset ι,
          ∑ i : s, ∑ j : s, (principal A s).adjugate j i * X i j =
            (principal A s).det - (principal A⁻¹ s).det)) := by sorry

end OMA.S_mo_323202
