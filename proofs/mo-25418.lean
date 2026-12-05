import OMAStatements.S_mo_25418

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

theorem OMA.solution : type_of% @OMA.S_mo_25418.main := by
  intro C _ _ _ X Y f g h
  let p := 𝟙 Y - CategoryStruct.comp g f
  have hp : CategoryStruct.comp p p = p := by
    simp [p, sub_comp, comp_sub, Category.assoc, ← Category.assoc f g f, h]
  obtain ⟨Z, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split Y p hp
  have hfr : CategoryStruct.comp f r = 0 := by
    calc
      _ = CategoryStruct.comp (CategoryStruct.comp f (CategoryStruct.comp r i)) r := by
        simp [Category.assoc, hir]
      _ = 0 := by rw [hri]; simp [p, comp_sub, ← Category.assoc, h]
  have hig : CategoryStruct.comp i g = 0 := by
    calc
      _ = CategoryStruct.comp i (CategoryStruct.comp (CategoryStruct.comp r i) g) := by
        simp [← Category.assoc, hir]
      _ = 0 := by rw [hri]; simp [p, sub_comp, Category.assoc, h]
  refine ⟨Z, i, ⟨BinaryCofan.IsColimit.mk _
    (fun a b => CategoryStruct.comp g a + CategoryStruct.comp r b) ?_ ?_ ?_⟩⟩
  · intro T a b
    change CategoryStruct.comp f _ = _
    simp [comp_add, ← Category.assoc, h, hfr]
  · intro T a b
    change CategoryStruct.comp i _ = _
    simp [comp_add, ← Category.assoc, hig, hir]
  · intro T a b m ha hb
    change CategoryStruct.comp f m = a at ha
    change CategoryStruct.comp i m = b at hb
    change Y ⟶ T at m
    change m = CategoryStruct.comp g a + CategoryStruct.comp r b
    have hsum : CategoryStruct.comp g f + CategoryStruct.comp r i = 𝟙 Y := by
      rw [hri]
      dsimp [p]
      abel
    have heq := congrArg (fun t : Y ⟶ Y => CategoryStruct.comp t m) hsum
    simpa only [add_comp, Category.assoc, Category.id_comp, ha, hb] using heq.symm
