import OMAStatements.S_mo_429021

theorem OMA.solution : type_of% @OMA.S_mo_429021.main := by
  intro a b c h
  let e : {p : (Fin a → Fin b) × (Fin b → Fin c) // p.2 ∘ p.1 = h} ≃
      Σ g : Fin b → Fin c, (i : Fin a) → {j : Fin b // g j = h i} :=
    ⟨fun ⟨⟨f,g⟩,e⟩ => ⟨g, fun i => ⟨f i, congrFun e i⟩⟩,
     fun ⟨g,f⟩ => ⟨(fun i => (f i).1, g), funext fun i => (f i).2⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_pi]
  apply Finset.sum_congr rfl
  intro g _
  simpa using (Fintype.prod_fiberwise' h (fun j => Fintype.card {y : Fin b // g y = j})).symm
