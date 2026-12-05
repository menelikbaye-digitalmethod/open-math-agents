import OMAStatements.S_mo_495205
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_495205.main := by
  intro K E R W _ _ _ _ _ _ _ n v u F A split compat J b r i
  classical
  dsimp only
  constructor
  · have h := (split.collectedBasis b).linearIndependent.comp
        (Subtype.val : {p : Sigma J // i ≤ u p.1 (v r)} → Sigma J) Subtype.val_injective
    simpa [Function.comp_def] using h
  · rw [compat]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      exact (le_iSup (fun w : {w : W // i ≤ u w (v r)} => A w.val) ⟨p.val.1, p.property⟩) (b p.val.1 p.val.2).property
    · apply iSup_le
      intro w
      have he : Submodule.map (A w.val).subtype (Submodule.span K (Set.range (b w.val))) = A w.val := by simp [(b w.val).span_eq]
      rw [← he, Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨⟨⟨w.val, j⟩, w.property⟩, rfl⟩
