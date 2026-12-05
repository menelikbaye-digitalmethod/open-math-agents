import OMAStatements.S_mo_216211

theorem OMA.solution : type_of% @OMA.S_mo_216211.main := by
  intro a₁ a₂ b₁ b₂
  constructor
  · rintro ⟨x, y, hsum, ha, hb, hc, hd⟩
    apply le_trans (b := x)
    · apply max_le <;> linarith
    · apply le_min <;> linarith
  · intro h
    let x := max a₁ (1 - b₂)
    have h1 : a₁ ≤ x := le_max_left _ _
    have h2 : 1 - b₂ ≤ x := le_max_right _ _
    have h3 : x ≤ b₁ := le_trans h (min_le_left _ _)
    have h4 : x ≤ 1 - a₂ := le_trans h (min_le_right _ _)
    exact ⟨x, 1 - x, by linarith, h1, h3, by linarith, by linarith⟩