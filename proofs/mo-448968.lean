import OMAStatements.S_mo_448968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448968.main := by
  intro K E L _ _ _ _ _ _ _ _ h x
  obtain ⟨i⟩ := h
  constructor
  · rintro ⟨y, hy⟩
    apply (IsGalois.mem_range_algebraMap_iff_fixed x).2
    intro a
    apply i.injective
    exact (hy (a.trans i)).trans (hy i).symm
  · rintro ⟨k, rfl⟩
    exact ⟨algebraMap K L k, fun e => e.commutes k⟩
