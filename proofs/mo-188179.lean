import OMAStatements.S_mo_188179

open CategoryTheory Category Functor OMA.S_mo_188179

theorem OMA.solution : type_of% @OMA.S_mo_188179.main := by
  intro C D E H _ _ _ _ G F G' F' G'' F'' a b c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U T
    refine ⟨{
      app := fun X =>
        G'.map (a.unit.app X ≫ T.app (G.obj X)) ≫ b.counit.app (U.obj (G.obj X))
      naturality := fun X Y f => by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [← assoc, ← G'.map_comp, ← assoc]
        have ha := a.unit.naturality f
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at ha
        rw [ha, assoc]
        have hT := T.naturality (G.map f)
        dsimp only [Functor.comp_obj, Functor.comp_map] at hT
        rw [hT, G'.map_comp, G'.map_comp, assoc, assoc]
        have hC := b.counit.naturality (U.map (G.map f))
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hC
        rw [hC, ← assoc, ← assoc, ← G'.map_comp]
    }, ⟨?_, fun X => rfl⟩, ?_⟩
    · intro X
      dsimp only
      rw [F'.map_comp, ← assoc]
      have hU := b.unit.naturality (a.unit.app X ≫ T.app (G.obj X))
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hU
      rw [← hU, assoc, b.right_triangle_components, comp_id]
    · intro S ⟨_, hS⟩
      ext X
      exact hS X
  · intro X
    simp
  · intro U V T T' S S' h1 h2 X
    dsimp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, Functor.comp_obj]
    rw [F''.map_comp, ← assoc, h2 X, assoc]
    have hT' := T'.naturality (S.app X)
    dsimp only [Functor.comp_obj, Functor.comp_map] at hT'
    rw [← hT', ← assoc, h1 X, assoc]
  · intro U V θ T S h X
    dsimp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, Functor.comp_obj]
    rw [F'.map_comp, ← assoc, h X, assoc]
