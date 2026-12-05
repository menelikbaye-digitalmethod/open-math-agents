import Mathlib

/-! Source: https://mathoverflow.net/questions/401843 -/

namespace OMA.S_mo_401843

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

/-- An extension maps to zero in the Serre quotient exactly when its quotient morphism has a section after allowing a Serre isomorphism in the source and an error with image in the Serre class. -/
theorem main : ∀ (C : Type u) [Category.{v} C] [Abelian C]
    (D : Type u') [Category.{v'} D] [Preadditive D]
    (P : ObjectProperty C) [P.IsSerreClass] (Q : C ⥤ D)
    [Q.IsLocalization P.isoModSerre] [Q.Additive]
    (S : ShortComplex C), S.ShortExact →
    ((∃ r : Q.obj S.X₃ ⟶ Q.obj S.X₂, r ≫ Q.map S.g = 𝟙 _) ↔
    ∃ (X' : C) (s : X' ⟶ S.X₃) (f : X' ⟶ S.X₂),
      P.isoModSerre s ∧ P (Abelian.image (f ≫ S.g - s))) := by sorry

end OMA.S_mo_401843
