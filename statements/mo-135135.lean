import Mathlib
/-! # A class preserved by symmetrization: discrete simplicial sets
https://mathoverflow.net/questions/135135

We model symmetric simplicial sets by presheaves on the category with the same
objects as the simplex category and all functions between the corresponding
finite ordinals. The left Kan extension followed by restriction is the
symmetrization appearing in the question. On discrete simplicial sets the
unit is an isomorphism, in particular a weak homotopy equivalence.
-/
namespace OMA.S_mo_135135
open CategoryTheory
noncomputable section
structure Shape where
  dim : ℕ
instance : Category Shape where
  Hom a b := Fin (a.dim+1) → Fin (b.dim+1)
  id _ := id
  comp f g := g ∘ f
def inclusion : SimplexCategory ⥤ Shape where
  obj a := ⟨a.len⟩
  map f := f.toOrderHom
  map_comp _ _ := rfl
abbrev L := (Functor.whiskeringLeft _ _ (Type 0)).obj inclusion.op
abbrev H := inclusion.op.lan (H := Type 0)
abbrev adj : H ⊣ L := inclusion.op.lanAdjunction _
theorem main : ∀ A : Type, IsIso (adj.unit.app ((Functor.const _).obj A)) := by sorry
end
end OMA.S_mo_135135
