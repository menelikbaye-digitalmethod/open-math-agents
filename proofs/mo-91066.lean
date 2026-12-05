import OMAStatements.S_mo_91066

-- Problem: b a⁺ b is not the image of a language avoiding finitely many factors (MathOverflow 91066)
-- Upstream: formal-conjectures statements/mo-91066.lean (declaration OMA.S_mo_91066.main)
-- Credit: @yhay81
-- The set K of words avoiding the factors in F is closed under taking factors, so it contains the
-- empty word as soon as it is nonempty, and then φ(K) contains the empty word, which b a⁺ b does not.

theorem OMA.solution : type_of% @OMA.S_mo_91066.main := by
  intro n w F h
  rw [Set.ext_iff] at h
  obtain ⟨u, hu, -⟩ := (h _).2 (Exists.intro 1 ⟨le_rfl, rfl⟩)
  have hnil : ∀ f ∈ F, ¬ f <:+: [] := by
    intro f hf hfi
    rw [List.infix_nil] at hfi
    subst hfi
    exact hu _ hf (List.nil_infix (l := u))
  obtain ⟨m, -, hm⟩ := (h []).1 ⟨[], hnil, rfl⟩
  cases hm
