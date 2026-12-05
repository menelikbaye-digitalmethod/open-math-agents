import OMAStatements.S_arxiv_2106_06496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06496.main := by
  intro V A src dst h a b hs hd
  obtain ⟨C, i, rfl⟩ := h a
  obtain ⟨j, rfl⟩ := C.full b ⟨i, by rw [← hs, C.source]⟩
    ⟨finRotate _ i, by rw [← hd, C.target]⟩
  have hij : j = i := C.vertex.injective (by rw [← C.source, ← C.source, hs])
  rw [hij]
