import OMAStatements.S_mo_77881
import Mathlib
open CategoryTheory OMA.S_mo_77881
private theorem faceLaw {C : Type*} [Category* C] (S : SimplicialObject C) (i : Fin 2) : S.σ (0 : Fin 1) ≫ S.δ i = 𝟙 _ := by
  unfold SimplicialObject.σ SimplicialObject.δ
  rw [← S.map_comp, ← S.map_id]
  congr 1
  apply Quiver.Hom.unop_inj
  ext x
  apply congrArg Fin.val
  exact @Subsingleton.elim (Fin 1) _ _ _
 theorem OMA.solution : type_of% @OMA.S_mo_77881.main := by
  intro C _ F
  constructor
  · rintro ⟨T, h⟩
    exact ⟨T.toFunctor, T.ε, T.δ, h⟩
  rintro ⟨G, e, d, ⟨c⟩⟩
  refine ⟨{ toFunctor := G, ε := e, δ := d, coassoc := ?_, left_counit := ?_, right_counit := ?_ }, ⟨c⟩⟩
  all_goals
    intro X
    apply (cancel_epi ((c.iso 0).hom.app X)).mp
    have a := c.degen_eq X 0 0
    change _ = _ ≫ d.app X at a
  · have b := c.degen_eq X 1 0
    have k := c.degen_eq X 1 1
    change _ = _ ≫ d.app (G.obj X) at b
    change _ = _ ≫ G.map (d.app X) at k
    erw [← Category.assoc, ← a, Category.assoc, ← k, ← Category.assoc ((c.iso 0).hom.app X), ← a, Category.assoc, ← b]
    erw [← Category.assoc, ← Category.assoc ((F.obj X).σ (0 : Fin 1)) ((F.obj X).σ (0 : Fin 2))]
    exact congrArg (fun f => f ≫ (c.iso 2).hom.app X) ((F.obj X).σ_comp_σ (i := (0 : Fin 1)) (j := 0) le_rfl).symm
  · have b := c.face_eq X 0 0
    change _ = _ ≫ e.app (G.obj X) at b
    erw [← Category.assoc, ← a, Category.assoc, ← b, ← Category.assoc, Category.comp_id, faceLaw, Category.id_comp]
  · have b := c.face_eq X 0 1
    change _ = _ ≫ G.map (e.app X) at b
    erw [← Category.assoc, ← a, Category.assoc, ← b, ← Category.assoc, Category.comp_id, faceLaw, Category.id_comp]
