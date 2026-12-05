import OMAStatements.S_arxiv_2110_09711

open OMA.S_arxiv_2110_09711 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_09711.main := by
  intro d a t z0 ha hg hz
  have hz' : z0 ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    have h := frontier_subset_closure hz
    rwa [isClosed_Icc.closure_eq] at h
  have h0 := hg (show (0 : Fin d → ℝ) ∈ Set.Icc (0 : Fin d → ℝ) 1 from
    ⟨le_refl _, zero_le_one⟩)
  have h1 := hg (show (1 : Fin d → ℝ) ∈ Set.Icc (0 : Fin d → ℝ) 1 from
    ⟨zero_le_one, le_refl _⟩)
  have ht : ∀ j, 0 ≤ t j := by
    intro j
    have := h0.1 j
    simpa [diagMap] using this
  have hat : ∀ j, a j + t j ≤ 1 := by
    intro j
    have := h1.2 j
    simpa [diagMap] using this
  have hz0 : ∀ j, 0 ≤ z0 j := fun j => hz'.1 j
  have hz1 : ∀ j, z0 j ≤ 1 := fun j => hz'.2 j
  -- free coordinates stay free
  have hfree : ∀ j, 0 < z0 j ∧ z0 j < 1 →
      0 < diagMap a t z0 j ∧ diagMap a t z0 j < 1 := by
    intro j hj
    have h1 := (ha j).1
    have h2 := (ha j).2
    have h3 := ht j
    have h4 := hat j
    simp only [diagMap]
    constructor
    · nlinarith [mul_pos h1 hj.1]
    · nlinarith [mul_pos h1 (sub_pos.mpr hj.2)]
  -- fixed coordinates of g z0 are fixed in z0
  have hfix : ∀ j, (diagMap a t z0 j = 0 ∨ diagMap a t z0 j = 1) → (z0 j = 0 ∨ z0 j = 1) := by
    intro j hj
    by_contra hcon
    push_neg at hcon
    have hf := hfree j ⟨lt_of_le_of_ne (hz0 j) (Ne.symm hcon.1), lt_of_le_of_ne (hz1 j) hcon.2⟩
    rcases hj with h | h <;> linarith [hf.1, hf.2]
  refine ⟨?_, ?_⟩
  · rintro y ⟨x, ⟨hx, hxz⟩, rfl⟩
    refine ⟨hg hx, ?_⟩
    intro j hj
    have := hxz j (hfix j hj)
    simp only [diagMap, this]
  · by_cases hall : ∀ j, (0 < diagMap a t z0 j ∧ diagMap a t z0 j < 1) → (0 < z0 j ∧ z0 j < 1)
    · left
      have hkey : ∀ j, (z0 j = 0 ∨ z0 j = 1) → diagMap a t z0 j = z0 j := by
        intro j hj
        have hnf : ¬ (0 < diagMap a t z0 j ∧ diagMap a t z0 j < 1) := by
          intro h
          have := hall j h
          rcases hj with h' | h' <;> linarith [this.1, this.2]
        have h1 := (ha j).1
        have h3 := ht j
        have h4 := hat j
        simp only [diagMap] at hnf ⊢
        rcases hj with h' | h'
        · rw [h'] at hnf ⊢
          simp only [mul_zero, zero_add] at hnf ⊢
          by_contra hne
          exact hnf ⟨lt_of_le_of_ne h3 (Ne.symm hne), by linarith⟩
        · rw [h'] at hnf ⊢
          simp only [mul_one] at hnf ⊢
          by_contra hne
          exact hnf ⟨by linarith, lt_of_le_of_ne h4 hne⟩
      ext x
      simp only [containingFace, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hx, h⟩
        refine ⟨hx, fun j hj => ?_⟩
        have hk := hkey j hj
        have := h j (by rw [hk]; exact hj)
        rw [this, hk]
      · rintro ⟨hx, h⟩
        refine ⟨hx, fun j hj => ?_⟩
        have hj' := hfix j hj
        rw [h j hj', hkey j hj']
    · right
      push_neg at hall
      obtain ⟨j, hj, hnj⟩ := hall
      simp only [faceDim]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨j, by simp [hj], by simpa using hnj⟩
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hfree i hi
