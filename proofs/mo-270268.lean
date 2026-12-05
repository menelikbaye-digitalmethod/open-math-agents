import OMAStatements.S_mo_270268
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270268.main) := by
  intro h
  let _ : TopologicalSpace Empty := ⊥
  have _ : DiscreteTopology Empty := ⟨rfl⟩
  let _ : MeasurableSpace Empty := borel Empty
  have _ : BorelSpace Empty := ⟨rfl⟩
  obtain ⟨x, -⟩ := h Empty (0 : MeasureTheory.Measure Empty) id
    (fun U _ hU => (Set.Nonempty.some hU).elim) continuous_id
    { measurable := measurable_id
      map_eq := by simp
      aeconst_set := fun s _ _ => by rw [MeasureTheory.ae_zero]; exact Filter.EventuallyConst.bot }
  exact x.elim
