import OMAStatements.S_mo_427888
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_427888 Opposite
private def zeroMap (a b : Shape) : a ⟶ b := InducedCategory.homMk (⟨fun _ => (pts b).point, rfl⟩ : Pointed.Hom _ _)
private def z : Shape := false
private def t : Shape := true
private def hi : IsInitial z := IsInitial.ofUniqueHom (zeroMap z) (by
  intro Y m
  ext x
  change Fin 1 at x
  have hx : x = 0 := Subsingleton.elim _ _
  subst x
  exact m.hom.map_point)
private def ht : IsTerminal z := IsTerminal.ofUniqueHom (fun a => zeroMap a z) (by
  intro X m
  ext x
  exact Subsingleton.elim (α := Fin 1) _ _)
private abbrev e := (evaluation Shapeᵒᵖ (Type)).obj (op z)
private abbrev d := Functor.const Shapeᵒᵖ (C := Type)
private noncomputable def adj₁ : e ⊣ d where
  unit := { app := fun F => (coconeOfDiagramTerminal hi.op F).ι
            naturality := by intro F G f; apply NatTrans.ext; funext j; exact (f.naturality (hi.op.from j)).symm }
  counit := 𝟙 _
  left_triangle_components F := by change F.map (hi.op.from (op z)) ≫ 𝟙 _ = _; rw [hi.op.hom_ext (hi.op.from (op z)) (𝟙 _), F.map_id]; simp
private noncomputable def adj₂ : d ⊣ e where
  unit := 𝟙 _
  counit := { app := fun F => (coneOfDiagramInitial ht.op F).π
              naturality := by intro F G f; apply NatTrans.ext; funext j; exact (f.naturality (ht.op.to j)).symm }
  right_triangle_components F := by change 𝟙 _ ≫ F.map (ht.op.to (op z)) = _; rw [ht.op.hom_ext (ht.op.to (op z)) (𝟙 _), F.map_id]; simp

theorem OMA.solution : type_of% @OMA.S_mo_427888.main := by
  refine ⟨e, d, ⟨adj₁⟩, ⟨adj₂⟩, inferInstance, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · intro X Y f
    refine ⟨f.app (op z), ?_⟩
    apply NatTrans.ext
    funext j
    simpa using (f.naturality (ht.op.to j)).symm
  · intro X Y f g h
    exact congrArg (fun k => NatTrans.app k (op z)) h
  · intro h
    obtain ⟨X, ⟨i⟩⟩ := h.mem_essImage (yoneda.obj t)
    let v := ((i.app (op z)).symm ≪≫ i.app (op t)).toEquiv
    have eq' : 𝟙 t = zeroMap t t := v.symm.injective (hi.hom_ext _ _)
    exact Bool.noConfusion (congrArg (fun f : t ⟶ t => f.hom.toFun true) eq')
