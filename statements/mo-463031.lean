import Mathlib

/-! Source: https://mathoverflow.net/questions/463031 -/

namespace OMA.S_mo_463031

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

/-- In a Serre quotient, the kernel and cokernel of a right fraction are obtained from the kernel and cokernel of its numerator, with the kernel arrow transported along the denominator. -/
theorem main : ∀ (C : Type u) [Category.{v} C] [Abelian C]
    (D : Type u') [Category.{v'} D] [Preadditive D]
    (P : ObjectProperty C) [P.IsSerreClass] (Q : C ⥤ D)
    [Q.IsLocalization P.isoModSerre] [Q.Additive]
    (X Y : C) (φ : Q.obj X ⟶ Q.obj Y),
  ∃ (X' : C) (s : X' ⟶ X) (f : X' ⟶ Y), P.isoModSerre s ∧ Q.map s ≫ φ = Q.map f ∧
    (∃ h : (Q.map (kernel.ι f) ≫ Q.map s) ≫ φ = 0,
      Nonempty (IsLimit (KernelFork.ofι (Q.map (kernel.ι f) ≫ Q.map s) h))) ∧
    (∃ h : φ ≫ Q.map (cokernel.π f) = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (Q.map (cokernel.π f)) h))) := by sorry

end OMA.S_mo_463031
