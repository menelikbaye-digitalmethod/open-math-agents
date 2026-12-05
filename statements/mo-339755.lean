import Mathlib
/-! # Relation between extensions and filtrations
https://mathoverflow.net/questions/339755
-/
namespace OMA.S_mo_339755
open CategoryTheory
universe u v
theorem main : ∀ {V : Type u} [Category.{v} V] [Abelian V] [HasExt.{v} V]
    {A B K T C D : V} (a : A ⟶ B) (p : B ⟶ K) (ap : a ≫ p = 0)
    (hs : (ShortComplex.mk a p ap).ShortExact) (b : B ⟶ T) [Mono b]
    (g : T ⟶ C) (ag : (a ≫ b) ≫ g = 0) (ht : (ShortComplex.mk (a ≫ b) g ag).ShortExact)
    (k : K ⟶ C) (h : p ≫ k = b ≫ g) (q : C ⟶ D) (z : k ≫ q = 0)
    (hu : (ShortComplex.mk k q z).ShortExact),
    hu.extClass.comp hs.extClass (by decide : 1 + 1 = 2) = 0 := by sorry
end OMA.S_mo_339755
