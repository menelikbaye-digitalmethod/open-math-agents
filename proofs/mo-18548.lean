import OMAStatements.S_mo_18548

open OMA.S_mo_18548

abbrev F : Set (Finset (Fin 3)) := ↑(Finset.univ.filter fun s : Finset (Fin 3) => s.card ≤ 1)
instance : DecidableRel (faceOrderWithTop (F := F)) := fun a b => by
  cases a <;> cases b <;> unfold faceOrderWithTop <;> infer_instance
theorem OMA.solution : type_of% @OMA.S_mo_18548.main := by
  refine ⟨F, by simp [IsSimplicialFaceFamily]; decide, by decide, fun ⟨L, h⟩ => ?_, fun ⟨L, h⟩ => ?_⟩
  · have k : ∀ t : F, {0} ⊆ t.1 → {1} ⊆ t.1 → False := by decide
    exact k _ ((h ⟨{0}, by decide⟩ (_ ⊔ ⟨{1}, by decide⟩)).1 le_sup_left) ((h ⟨{1}, by decide⟩ _).1 le_sup_right)
  · let a : Option F := some ⟨{0}, by decide⟩
    let b : Option F := some ⟨{1}, by decide⟩
    let c : Option F := some ⟨{2}, by decide⟩
    have k : ∀ s s' i i' : Option F, faceOrderWithTop b s → faceOrderWithTop a s → faceOrderWithTop c s' →
        faceOrderWithTop a s' → faceOrderWithTop i b → faceOrderWithTop i a → faceOrderWithTop i' c →
        faceOrderWithTop i' a → i = i' ∧ s = s' := by decide
    obtain ⟨h1, h2⟩ := k (b ⊔ a) (c ⊔ a) (b ⊓ a) (c ⊓ a) ((h _ _).1 le_sup_left) ((h _ _).1 le_sup_right)
      ((h _ _).1 le_sup_left) ((h _ _).1 le_sup_right) ((h _ _).1 inf_le_left) ((h _ _).1 inf_le_right)
      ((h _ _).1 inf_le_left) ((h _ _).1 inf_le_right)
    exact absurd (eq_of_inf_eq_sup_eq h1 h2) (by decide)
