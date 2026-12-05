import OMAStatements.S_mo_446891


open OMA.S_mo_446891

private theorem memFixed {G : Type} [AddCommGroup G] {σ : G ≃+ G} {x : G} :
    x ∈ fixed σ ↔ σ x = x := by
  simp [fixed, AddMonoidHom.mem_ker, sub_eq_zero]

private theorem memAnti {G : Type} [AddCommGroup G] {σ : G ≃+ G} {x : G} :
    x ∈ antiFixed σ ↔ σ x = -x := by
  simp [antiFixed, AddMonoidHom.mem_ker, eq_neg_iff_add_eq_zero]

theorem OMA.solution : type_of% @OMA.S_mo_446891.main := by
  intro G _ _ σ hσ
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ⟨QuotientAddGroup.quotientKerEquivRange (addition σ)⟩⟩
  · apply le_antisymm
    · rintro _ ⟨⟨f, a⟩, rfl⟩
      exact (fixed σ ⊔ antiFixed σ).add_mem (AddSubgroup.mem_sup_left f.property)
        (AddSubgroup.mem_sup_right a.property)
    · refine sup_le ?_ ?_
      · intro f hf
        exact ⟨(⟨f, hf⟩, 0), by simp [addition]⟩
      · intro a ha
        exact ⟨(0, ⟨a, ha⟩), by simp [addition]⟩
  · intro x
    have hf : x + σ x ∈ fixed σ := memFixed.mpr (by rw [map_add, hσ]; ac_rfl)
    have ha : x - σ x ∈ antiFixed σ := memAnti.mpr (by rw [map_sub, hσ, neg_sub])
    refine ⟨(⟨_, hf⟩, ⟨_, ha⟩), ?_⟩
    change (x + σ x) + (x - σ x) = x + x
    abel
  · intro x hx
    have hf := memFixed.mp hx.1
    have ha := memAnti.mp hx.2
    exact eq_neg_iff_add_eq_zero.mp (hf.symm.trans ha)
  · intro z
    change (z.1 : G) + (z.2 : G) = 0 ↔ _
    exact eq_neg_iff_add_eq_zero.symm
