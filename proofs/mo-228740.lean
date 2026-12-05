import OMAStatements.S_mo_228740


theorem OMA.solution : type_of% @OMA.S_mo_228740.main := by
  intro T _
  have submodular (F : Bool × Bool → ℝ)
      (h : F (false, false) + F (true, true) ≤ F (false, true) + F (true, false)) :
      ∀ x y : Bool × Bool, F (x ⊓ y) + F (x ⊔ y) ≤ F x + F y := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact le_rfl
      | exact le_of_eq (add_comm _ _)
      | exact h
      | exact h.trans_eq (add_comm _ _)
  have hChoose : ∃ e : Equiv.Perm Bool,
      T false (e false) + T true (e true) ≤ T false (e true) + T true (e false) := by
    rcases le_total (T false false + T true true) (T false true + T true false) with h | h
    · exact ⟨Equiv.refl _, h⟩
    · exact ⟨Equiv.swap false true, by simpa using h⟩
  obtain ⟨e, he⟩ := hChoose
  refine ⟨e, submodular (fun x => T x.1 (e x.2)) he, ?_⟩
  intro x
  constructor
  · intro hx y
    simpa only [Equiv.apply_symm_apply] using hx (y.1, e.symm y.2)
  · intro hx y
    exact hx (y.1, e y.2)
