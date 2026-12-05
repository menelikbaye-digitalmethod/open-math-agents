import Mathlib
/-!
# Organizing mirror pairs
Source: https://mathoverflow.net/questions/356911

Parametrize by the types of complex and symplectic inputs and their chosen
categories. A morphism consists of functors on both sides with an invertible
natural comparison of the square; we do not require geometric maps.
-/
namespace OMA.S_mo_356911
open CategoryTheory
universe i j u v u' v'
variable {I : Type i} {J : Type j}
structure MirrorPair (A : I → Cat.{v,u}) (B : J → Cat.{v',u'}) where
  complex : I
  symplectic : J
  mirror : A complex ≌ B symplectic
variable {A : I → Cat.{v,u}} {B : J → Cat.{v',u'}}
structure Square (P Q : MirrorPair A B) where
  left : A P.complex ⥤ A Q.complex
  right : B P.symplectic ⥤ B Q.symplectic
  comparison : P.mirror.functor ⋙ right ≅ left ⋙ Q.mirror.functor

def squareId (P : MirrorPair A B) : Square P P where
  left := 𝟭 _
  right := 𝟭 _
  comparison := Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm

def squareComp {P Q R : MirrorPair A B} (f : Square P Q) (g : Square Q R) : Square P R where
  left := f.left ⋙ g.left
  right := f.right ⋙ g.right
  comparison := (Functor.associator ..).symm ≪≫ Functor.isoWhiskerRight f.comparison _ ≪≫ Functor.associator .. ≪≫ Functor.isoWhiskerLeft _ g.comparison ≪≫ (Functor.associator ..).symm

def squareStruct (A : I → Cat.{v,u}) (B : J → Cat.{v',u'}) : CategoryStruct (MirrorPair A B) where
  Hom := Square
  id := squareId
  comp := squareComp

theorem main : ∀ {I : Type i} {J : Type j} (A : I → Cat.{v,u}) (B : J → Cat.{v',u'}), ∃ c : Category (MirrorPair A B), c.toCategoryStruct = squareStruct A B := by sorry
end OMA.S_mo_356911
