import OMAStatements.S_mo_275666

private def tri (a : ℕ) := a * (a + 1) / 2

private lemma bound {a : ℕ} (h : tri a ≤ 200) : a < 21 := by
  by_contra! ha
  have := Nat.mul_le_mul ha (show 22 ≤ a + 1 by omega)
  unfold tri at h
  omega

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_275666.main := by
  intro n hn hN
  have table : ∀ j : Fin 201, 0 < j.val →
      ((¬ ∃ a b c : Fin 21, 0 < a.val ∧ 0 < b.val ∧ 0 < c.val ∧
        tri a + tri b + tri c = j.val) ↔ j.val ∈ ({1,2,4,6,11,20,29} : Finset ℕ)) := by
    decide +kernel
  rw [← table ⟨n,by omega⟩ hn]
  apply not_congr
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,e⟩
    change tri a + tri b + tri c = n at e
    exact ⟨⟨a,bound (by omega)⟩,⟨b,bound (by omega)⟩,⟨c,bound (by omega)⟩,ha,hb,hc,e⟩
  · rintro ⟨a,b,c,ha,hb,hc,e⟩
    exact ⟨a.val,b.val,c.val,ha,hb,hc,e⟩
