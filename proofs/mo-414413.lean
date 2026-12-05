import OMAStatements.S_mo_414413

open OMA.S_mo_414413

theorem OMA.solution : type_of% @OMA.S_mo_414413.main := by
  intro G _ H
  constructor
  · intro h2 g hg x
    by_cases hx : x ∈ H
    · exact Or.inl hx
    right
    have hab : ((1 : G) : G ⧸ H) ≠ ((g : G) : G ⧸ H) := by
      rw [Ne, QuotientGroup.eq]; simpa using hg
    have hcd : ((1 : G) : G ⧸ H) ≠ ((x : G) : G ⧸ H) := by
      rw [Ne, QuotientGroup.eq]; simpa using hx
    obtain ⟨y, hy1, hy2⟩ := h2 _ _ _ _ hab hcd
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at hy1 hy2
    have hyH : y ∈ H := by simpa using hy1
    refine ⟨y, hyH, (y * g)⁻¹ * x, hy2, ?_⟩
    group
  · intro hdc a b c d hab hcd
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective d
    rw [Ne, QuotientGroup.eq] at hab hcd
    rcases hdc (p⁻¹ * q) hab (r⁻¹ * s) with h | ⟨h₁, hh₁, h₂, hh₂, he⟩
    · exact absurd h hcd
    refine ⟨r * h₁ * p⁻¹, ?_, ?_⟩
    · rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul]
      have : (r * h₁ * p⁻¹ * p)⁻¹ * r = h₁⁻¹ := by group
      rw [this]; exact H.inv_mem hh₁
    · rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul]
      have : (r * h₁ * p⁻¹ * q)⁻¹ * s = h₂ := by
        rw [show s = r * (r⁻¹ * s) by group, he]; group
      rw [this]; exact hh₂
