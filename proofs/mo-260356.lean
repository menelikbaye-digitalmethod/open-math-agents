import OMAStatements.S_mo_260356

open OMA.S_mo_260356

theorem OMA.solution : type_of% @OMA.S_mo_260356.main := by
  intro V W G H
  let Φ (a : (G ≃g G) × (H ≃g H)) : tensorGraph G H ≃g tensorGraph G H :=
    ⟨a.1.toEquiv.prodCongr a.2.toEquiv, fun {x y} =>
      and_congr a.1.map_rel_iff a.2.map_rel_iff⟩
  refine ⟨Φ, fun _ _ _ => rfl, ?_, ?_⟩
  · intro a b
    apply RelIso.ext
    intro x
    rfl
  · rintro ⟨v⟩ ⟨w⟩ a b hab
    apply Prod.ext
    · apply RelIso.ext
      intro x
      exact congrArg (fun f : tensorGraph G H ≃g tensorGraph G H => (f (x, w)).1) hab
    · apply RelIso.ext
      intro y
      exact congrArg (fun f : tensorGraph G H ≃g tensorGraph G H => (f (v, y)).2) hab
