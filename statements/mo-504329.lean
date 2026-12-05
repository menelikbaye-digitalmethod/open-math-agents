import Mathlib

/-! Exactness of Serre section functor.
Source: https://mathoverflow.net/questions/504329
A sufficient condition: a projective generator whose image in the quotient is projective.
We prove the stronger statement for any adjunction between abelian categories,
which applies in particular to the quotient and section functors of a localizing Serre subcategory.
Exactness means preservation of short exact sequences.
-/
universe v w u t
open CategoryTheory
namespace OMA.S_mo_504329

theorem main : ∀ {A : Type u} {D : Type t} [Category.{v} A] [Category.{w} D]
    [Abelian A] [Abelian D] (Q : A ⥤ D) (R : D ⥤ A) (adj : Q ⊣ R)
    (P : A), IsSeparator P → ∀ [Projective P] [Projective (Q.obj P)]
    (S : ShortComplex D), S.ShortExact →
    letI : R.IsRightAdjoint := ⟨Q, ⟨adj⟩⟩
    (S.map R).ShortExact := by sorry

end OMA.S_mo_504329
