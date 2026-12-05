import OMAStatements.S_mo_303995
import Mathlib

theorem OMA.aux303995 {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (A : Set X) (hA : IsClosed A) : OMA.S_mo_303995.Lifts A := by
  intro L hL
  have hm : IsClosedMap (Subtype.val : A → X) := hA.isClosedMap_subtype_val
  have h1 : IsClosed (Subtype.val '' L) := hm _ hL.isClosed
  have h2 : IsClosed (Subtype.val '' Lᶜ) := hm _ hL.compl.isClosed
  obtain ⟨C, hC, hLC, hCU⟩ := exists_clopen_of_closed_subset_open h1 h2.isOpen_compl (by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    exact hb (Subtype.val_injective hba ▸ ha))
  refine ⟨C, hC, ?_⟩
  ext a
  constructor
  · intro ha
    by_contra hna
    exact hCU ha ⟨a, hna, rfl⟩
  · intro ha
    exact hLC ⟨a, ha, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_303995.main := by
  intro X _ _ _ _ Y Z hY hZ
  exact ⟨OMA.aux303995 _ (hY.inter hZ), OMA.aux303995 _ (hY.union hZ)⟩

