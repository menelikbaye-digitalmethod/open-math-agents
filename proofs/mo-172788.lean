import OMAStatements.S_mo_172788

theorem OMA.solution : type_of% @OMA.S_mo_172788.main := by
  intro M φ hφ f g
  have hs := (M.symplectomorphism_def φ).mp hφ
  have hX : ∀ (h : M.SmoothFunctions) (x : M.M),
      M.X (M.pullback φ h) = M.pullback_vector_inv φ (M.X h) := by
    intro h x
    apply M.ω_separating x
    intro v
    rw [M.hamiltonian, M.pullback_d, ← M.hamiltonian, ← hs x,
      M.pullback_vector_inv_spec φ hφ]
  apply M.eval_ext
  intro x
  rw [M.poissonBracket_def, M.pullback_eval, M.poissonBracket_def, hX f x, hX g x, ← hs x,
    M.pullback_vector_inv_spec φ hφ, M.pullback_vector_inv_spec φ hφ]
