import OMAStatements.S_arxiv_1809_10090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_10090.main := by
  intro ι U W _ _ _ _ _ I B root weight d rootI horth hroot hweight
  obtain ⟨hd, hB⟩ := hweight
  refine ⟨fun i => hd i, fun i j => ?_⟩
  have hsplit : weight i = ((weight i).1, 0) + (0, (weight i).2) := by
    ext <;> simp
  have h1 : B (weight i) (root j) = B ((weight i).1, 0) (rootI j, 0) := by
    rw [hroot j, hsplit, map_add, LinearMap.add_apply, horth]
    simp
  have h2 := hB i j
  rw [h1] at h2
  simp only [LinearMap.BilinForm.comp_apply, LinearMap.inl_apply]
  rw [h2]
  by_cases h : i = j
  · subst h; simp
  · have h' : (i : ι) ≠ (j : ι) := fun e => h (Subtype.ext e)
    simp [h, h']
