import OMAStatements.S_mo_182300


open OMA.S_mo_182300

theorem OMA.solution : type_of% @OMA.S_mo_182300.main := by
  classical
  refine ⟨ℕ∞, inferInstance, ?_, ?_⟩
  · let f : ℕ∞ → ℕ∞ := fun x => if x = ⊤ then ⊤ else 0
    have mon : Monotone f := by
      intro x y h
      by_cases hx : x = ⊤
      · have hy : y = ⊤ := top_unique (hx ▸ h)
        simp [f, hx, hy]
      · simp [f, hx]
    refine ⟨ClosureOperator.id _, ClosureOperator.id _, f, mon, fun _ => le_rfl, ?_⟩
    intro hc
    let e : ℕ → ℕ∞ := fun n => n
    have hd : Directed (· ≤ ·) e :=
      (show Monotone e from fun _ _ h => by dsimp [e]; exact_mod_cast h).directed_le
    have h := hc.map_sSup (Set.range_nonempty e) hd.directedOn_range
    rw [sSup_range, ← Set.range_comp, sSup_range] at h
    simp [e, f, Function.comp_def, ENat.iSup_natCast] at h
  · let c : ClosureOperator ℕ∞ := {
      toFun := fun _ => ⊤
      monotone' := fun _ _ _ => le_rfl
      le_closure' := fun _ => le_top
      idempotent' := fun _ => rfl }
    refine ⟨c, ClosureOperator.id _, id, monotone_id, ScottContinuous.id, ?_⟩
    intro h
    have h0 : (⊤ : ℕ∞) ≤ 0 := h 0
    simp at h0
