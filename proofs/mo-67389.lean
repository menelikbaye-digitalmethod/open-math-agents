import OMAStatements.S_mo_67389
import Mathlib
open CategoryTheory OMA.S_mo_67389
private abbrev B := Discrete Bool
private abbrev i : B ⥤ B := (Functor.const B).obj ⟨false⟩
private instance {c : B} (x y : Over c) : Subsingleton (x ⟶ y) := ⟨by
  intro a b
  ext
  apply Subsingleton.elim⟩
private def arr {c : B} (x y : Over c) : x ⟶ y :=
  Over.homMk (eqToHom (Discrete.ext ((Discrete.eq_of_hom x.hom).trans
    (Discrete.eq_of_hom y.hom).symm))) (Subsingleton.elim _ _)
private abbrev P : Bᵒᵖ ⥤ Type := (Functor.const _).obj Bool
private def vary (f : Bool → Bool) : P ⟶ P where
  app x := TypeCat.ofHom (fun _ : Bool => f x.unop.as)
  naturality x y h := by
    obtain rfl : x = y := Opposite.unop_injective
      (Discrete.ext (Discrete.eq_of_hom h.unop).symm)
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_67389.main := by
  refine ⟨B, B, inferInstance, inferInstance, i, ?_, ?_, ?_⟩
  · intro c
    let F := Over.post (X := c) i
    let L : Over (i.obj c) ⥤ Over c := (Functor.const _).obj (Over.mk (𝟙 c))
    let adj : L ⊣ F := Adjunction.mkOfUnitCounit
      { unit := { app := fun _ => arr .., naturality := by intros; ext; apply Subsingleton.elim }
        counit := { app := fun _ => arr .., naturality := by intros; ext; apply Subsingleton.elim }
        left_triangle := by ext; apply Subsingleton.elim
        right_triangle := by ext; apply Subsingleton.elim }
    exact ⟨⟨fun {x y} h => ⟨arr x y, Subsingleton.elim _ _⟩⟩,
      ⟨fun _ => Subsingleton.elim _ _⟩, ⟨L, ⟨adj⟩⟩⟩
  · intro hf
    let a : (restrict i).obj P ⟶ (restrict i).obj P := vary id
    obtain ⟨b, hb⟩ := hf.map_surjective a
    have h0 := congrArg (fun t => t.app (Opposite.op (Discrete.mk false)) false) hb
    have h1 := congrArg (fun t => t.app (Opposite.op (Discrete.mk true)) false) hb
    exact Bool.noConfusion (h0.symm.trans h1)
  · intro hf
    have h : vary id = vary (fun _ => false) := hf.map_injective (by rfl)
    exact Bool.noConfusion
      (congrArg (fun t => t.app (Opposite.op (Discrete.mk true)) false) h)
