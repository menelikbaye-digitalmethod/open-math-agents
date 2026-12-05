import OMAStatements.S_mo_357918

theorem OMA.solution : type_of% @OMA.S_mo_357918.main := by
  intro n H hHclosed
  constructor
  · intro hinv
    let K : AddSubgroup (Fin n → ℝ) :=
      { carrier := {v | (v, (0 : Fin n → ℝ)) ∈ H}
        add_mem' := fun {a b} ha hb => by
          have := H.add_mem ha hb
          simpa using this
        zero_mem' := H.zero_mem
        neg_mem' := fun {a} ha => by
          have := H.neg_mem ha
          simpa using this }
    have hKclosed : IsClosed (K : Set (Fin n → ℝ)) :=
      hHclosed.preimage (continuous_id.prodMk continuous_const)
    have hswap : ∀ v w : Fin n → ℝ, (v, w) ∈ H → (w, -v) ∈ H := by
      intro v w hvw
      have h := hinv 0 1 (-1) 0 (by norm_num) v w hvw
      simpa using h
    have hproj1 : ∀ v w : Fin n → ℝ, (v, w) ∈ H → (w, 0) ∈ H := by
      intro v w hvw
      have h1 := hinv 1 0 (-1) 1 (by norm_num) v w hvw
      simp only [one_zsmul, neg_zsmul, sub_neg_eq_add, zero_zsmul, sub_zero] at h1
      have h2 := H.sub_mem h1 hvw
      simpa using h2
    have hproj2 : ∀ v w : Fin n → ℝ, (v, w) ∈ H → (v, 0) ∈ H := by
      intro v w hvw
      have h1 := hswap v w hvw
      have h2 := hproj1 w (-v) h1
      have h3 := H.neg_mem h2
      simpa using h3
    refine ⟨K, hKclosed, ?_⟩
    ext ⟨v, w⟩
    simp only [AddSubgroup.mem_prod, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_setOf_eq, K]
    constructor
    · intro hvw
      exact ⟨hproj2 v w hvw, hproj1 v w hvw⟩
    · rintro ⟨hv, hw⟩
      have h0w : ((0 : Fin n → ℝ), w) ∈ H := by
        have h1 := hswap w 0 hw
        have h2 := H.neg_mem h1
        simpa using h2
      have hsum := H.add_mem hv h0w
      simpa using hsum
  · rintro ⟨K, _hKclosed, rfl⟩ a b c d _hdet v w ⟨hv, hw⟩
    exact ⟨K.sub_mem (K.zsmul_mem hv d) (K.zsmul_mem hw c),
      K.sub_mem (K.zsmul_mem hw a) (K.zsmul_mem hv b)⟩
