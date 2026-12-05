import Mathlib
/-! # Functor of Artinian rings in deformation theory
https://mathoverflow.net/questions/134144
-/
namespace OMA.S_mo_134144
open CategoryTheory
universe u
structure Obj (k : Type u) [Field k] where
  R : Type u
  [ring : CommRing R]
  [localInst : IsLocalRing R]
  [alg : Algebra k R]
  residue : Function.Bijective (algebraMap k (IsLocalRing.ResidueField R))
  complete : IsAdicComplete (IsLocalRing.maximalIdeal R) R
variable {k : Type u} [Field k]
instance (A : Obj k) : CommRing A.R := A.ring
instance (A : Obj k) : IsLocalRing A.R := A.localInst
instance (A : Obj k) : Algebra k A.R := A.alg
structure Hom (A B : Obj k) where
  f : A.R →ₐ[k] B.R
  [loc : IsLocalHom f]
instance {A B : Obj k} (f : Hom A B) : IsLocalHom f.f := f.loc
instance : Category (Obj k) where
  Hom := Hom
  id A := { f := AlgHom.id k A.R, loc := ⟨fun _ h => h⟩ }
  comp f g := { f := g.f.comp f.f, loc := ⟨fun a h => IsLocalHom.map_nonunit (f := f.f) a (IsLocalHom.map_nonunit (f := g.f) (f.f a) h)⟩ }
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl
abbrev Art (k : Type u) [Field k] := ObjectProperty.FullSubcategory (fun A : Obj k => IsArtinianRing A.R)
/-- The inverse limit over Artinian test algebras under A. In the usual deformation
setting, the quotients by powers of the maximal ideal compute this limit. -/
def Hat (G : Art k ⥤ Type u) (A : Obj k) :=
  {x : (B : Art k) → (A ⟶ B.obj) → G.obj B // ∀ B C (f : A ⟶ B.obj) (g : B ⟶ C), G.map g (x B f) = x C (f ≫ g.hom)}
theorem main : ∀ (k : Type u) [Field k] [IsAlgClosed k], ∃ F : Obj k ⥤ Type u, ¬ ∃ G : Art k ⥤ Type u, ∀ A, Nonempty (F.obj A ≃ Hat G A) := by sorry
end OMA.S_mo_134144
