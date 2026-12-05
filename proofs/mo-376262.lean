import OMAStatements.S_mo_376262

theorem OMA.solution : type_of% @OMA.S_mo_376262.main := by
  intro E _ _ _ φ hφ hne h0
  obtain ⟨F, ⟨hF0, hF⟩, huniq⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts (A := E) ⟨φ, hφ⟩
      (a₀ := 0) (e₀ := 0) (by simp [h0]) (fun a => by simpa using hne a)
  refine ⟨F, ⟨F.continuous, hF0, fun x => (congrFun hF x).symm⟩, ?_⟩
  rintro ψ ⟨hψc, hψ0, hψ⟩
  have := huniq ⟨ψ, hψc⟩ ⟨hψ0, funext fun x => (hψ x).symm⟩
  exact congrArg (fun G : C(E, ℂ) => (G : E → ℂ)) this
