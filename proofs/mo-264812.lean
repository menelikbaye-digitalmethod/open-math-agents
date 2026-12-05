import OMAStatements.S_mo_264812

theorem OMA.solution : type_of% @OMA.S_mo_264812.main :=
  ⟨fun 𝕜 _ _ _ _ _ _ _ _ _ _ => .of_locallyCompactSpace 𝕜, ℕ → ZMod 2, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun _ =>
    have := Module.finite_of_finite (ZMod 2) (M := ℕ → ZMod 2); not_finite (ℕ → ZMod 2)⟩
