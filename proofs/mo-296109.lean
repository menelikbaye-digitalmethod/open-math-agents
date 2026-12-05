import OMAStatements.S_mo_296109
import Mathlib
open OMA.S_mo_296109
theorem OMA.solution : type_of% @OMA.S_mo_296109.main := by
  classical
  intro K L _ _ _ _
  let v : Vertex K L := ⟨⊥, inferInstance⟩
  have hv (g : L ≃ₐ[K] L) : act g v = v := by
    apply Subtype.ext
    change (⊥ : IntermediateField K L).map g.toAlgHom = ⊥
    simp
  refine ⟨v, rfl, hv, ?_⟩
  intro s hs
  constructor
  · intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl (bot_le : (⊥ : IntermediateField K L) ≤ y.val)
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Or.inr (bot_le : (⊥ : IntermediateField K L) ≤ x.val)
    exact hs x hx y hy
  · intro g
    rw [Finset.image_insert, hv]
