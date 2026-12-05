import OMAStatements.S_mo_323878

-- Shorter proof of MathOverflow 323878.
-- Shorter proof contributor: @a847778751-sys

theorem OMA.solution : type_of% @OMA.S_mo_323878.main := by
  intro k V _ _ _ C _
  have injective (L : Submodule k V) (h : Disjoint L C) :
      Function.Injective (C.mkQ.domRestrict L) := by
    simpa [Submodule.ker_mkQ] using h
  have dimension (L : Submodule k V) (h : Disjoint L C) :
      Module.finrank k (L.map C.mkQ) = Module.finrank k L := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (injective L h)
  refine ⟨fun L hL h => ⟨(dimension L h).trans hL, injective L h⟩, ?_⟩
  intro A G hA hG h
  obtain ⟨L, hL⟩ := hG
  have hAC := (h L hL).2.2.mono_left (h L hL).2.1
  refine ⟨(dimension A hAC).trans hA, ?_, by simp only [Set.image_iUnion, Submodule.map_coe]⟩
  intro M hM
  obtain ⟨hMdim, hAM, hMC⟩ := h M hM
  exact ⟨(dimension M hMC).trans hMdim, Submodule.map_mono hAM⟩
