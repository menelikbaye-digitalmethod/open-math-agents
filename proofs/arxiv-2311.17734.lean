import OMAStatements.S_arxiv_2311_17734

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17734.main := by
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  let e : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 2)) := fun i => EuclideanSpace.single i 1
  have he : ∀ i j, inner ℝ (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simp [e, EuclideanSpace.inner_single_left]
  let idx : Fin (2 * (m + 1)) → Fin (m + 2) := fun k => ⟨k.val / 2 + 1, by omega⟩
  have hidx : ∀ k, (0 : Fin (m + 2)) ≠ idx k := by
    intro k h
    have := congrArg Fin.val h
    simp [idx] at this
  let sg : Fin (2 * (m + 1)) → ℝ := fun k => if k.val % 2 = 0 then 1 else -1
  have ha : Real.sqrt (1 / 3) * Real.sqrt (1 / 3) = 1 / 3 := Real.mul_self_sqrt (by norm_num)
  have hb : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  let v : Fin (2 * (m + 1)) → EuclideanSpace ℝ (Fin (m + 2)) := fun k =>
    Real.sqrt (1 / 3) • e 0 + (sg k * Real.sqrt (2 / 3)) • e (idx k)
  have key : ∀ k l, inner ℝ (v k) (v l) =
      1 / 3 + sg k * sg l * (2 / 3) * (if idx k = idx l then 1 else 0) := by
    intro k l
    have h1 : ¬ (idx k = 0) := fun h => hidx k h.symm
    simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, he,
      if_neg (hidx l), if_neg h1, if_true, conj_trivial]
    by_cases h : idx k = idx l
    · rw [if_pos h]
      linear_combination ha + sg k * sg l * hb
    · rw [if_neg h]
      linear_combination ha
  have hsg : ∀ k, sg k * sg k = 1 := by
    intro k
    simp only [sg]
    split_ifs <;> norm_num
  have hself : ∀ k, inner ℝ (v k) (v k) = 1 := by
    intro k
    rw [key, if_pos rfl, hsg]
    norm_num
  have hne : ∀ k l, k ≠ l → inner ℝ (v k) (v l) = 1 / 3 ∨ inner ℝ (v k) (v l) = -1 / 3 := by
    intro k l hkl
    rw [key]
    by_cases h : idx k = idx l
    · right
      have h2 : k.val / 2 = l.val / 2 := by
        have := congrArg Fin.val h
        simpa [idx] using this
      have h3 : k.val ≠ l.val := fun h => hkl (Fin.ext h)
      have h4 : sg k * sg l = -1 := by
        simp only [sg]
        have h5 : k.val % 2 ≠ l.val % 2 := by omega
        split_ifs <;> first | omega | norm_num
      rw [if_pos h, h4]
      norm_num
    · left
      rw [if_neg h]
      ring
  have hinj : Function.Injective v := by
    intro k l hkl
    by_contra hne'
    have h1 := hself k
    rw [hkl] at h1
    have h2 := hself l
    rcases hne k l hne' with h | h <;> rw [hkl] at h <;> linarith
  refine ⟨Finset.univ.image v, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    have := hself k
    rw [real_inner_self_eq_norm_sq] at this
    have hn := norm_nonneg (v k)
    nlinarith
  · intro x hx y hy hxy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hy
    exact hne k l (fun h => hxy (by rw [h]))
