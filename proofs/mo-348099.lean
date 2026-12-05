import OMAStatements.S_mo_348099

open OMA.S_mo_348099

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_348099.main := by
  intro C inst A₁ A₂ B₁ B₂ e₁ e₂ f r₁ s₁ r₂ s₂ comm h₁ k₁ h₂ k₂
  subst e₁
  subst e₂
  let b := s₁ ≫ f ≫ r₂
  have left : r₁ ≫ b = f ≫ r₂ := by
    simpa [b, Category.assoc, k₂] using congrArg (fun t => t ≫ r₂) comm
  have right : b ≫ s₂ = s₁ ≫ f := by
    simpa [b, Category.assoc, reassoc_of% k₁] using (congrArg (fun t => s₁ ≫ t) comm).symm
  change IsIso b ↔ _
  constructor
  · intro hb
    refine ⟨r₂ ≫ inv b ≫ s₁, ?_, ?_⟩
    · rw [← Category.assoc, ← left]
      simp
    · rw [Category.assoc, Category.assoc, ← right]
      simp
  · rintro ⟨g, fg, gf⟩
    refine ⟨⟨s₂ ≫ g ≫ r₁, ?_, ?_⟩⟩
    · rw [← Category.assoc, right]
      simp [Category.assoc, reassoc_of% fg, k₁]
    · rw [Category.assoc, Category.assoc, left]
      simp [← Category.assoc, gf, k₂]
