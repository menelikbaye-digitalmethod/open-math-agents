import Mathlib
/-! # What information can one recover from the induced map on homology?
https://mathoverflow.net/questions/99273

A periodicity obstruction from the determinant in any one homology degree.
The functor argument is general: only functoriality of homology is needed.
The comparison isomorphism includes the choice of basis on the simplicial side. -/
namespace OMA.S_mo_99273
open CategoryTheory
theorem main : ∀ (X : TopCat.{0}) (f : End X) (F : TopCat.{0} ⥤ ModuleCat.{0} ℚ)
    (d : ℕ) (γ : (Fin d → ℚ) ≃ₗ[ℚ] F.obj X) (A : Matrix (Fin d) (Fin d) ℚ),
    (∀ v, F.map f (γ v) = γ (A.mulVec v)) →
    ∀ k : ℕ, 0 < k → f ^ k = 1 → A.det ^ k = 1 := by sorry
end OMA.S_mo_99273
