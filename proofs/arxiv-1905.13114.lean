import OMAStatements.S_arxiv_1905_13114

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_13114.main := by
  intro α β h₁ h₂ z hz
  have hl1 : 0 < Real.log ‖α‖ := Real.log_pos h₁
  have hl2 : Real.log ‖α‖ ≤ Real.log ‖β‖ :=
    Real.log_le_log (by linarith) h₂
  have hd : 0 < Real.log ‖α‖ + Real.log ‖β‖ := by linarith
  have hp : 0 < OMA.S_arxiv_1905_13114.k₁ α β := div_pos hl1 hd
  have hpq : OMA.S_arxiv_1905_13114.k₁ α β ≤ OMA.S_arxiv_1905_13114.k₂ α β :=
    div_le_div_of_nonneg_right hl2 hd.le
  generalize OMA.S_arxiv_1905_13114.k₁ α β = p at hp hpq ⊢
  generalize OMA.S_arxiv_1905_13114.k₂ α β = q at hpq ⊢
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  generalize ha : ‖z.1‖ ^ 2 = a
  generalize hb : ‖z.2‖ ^ 2 = b
  have ha0 : 0 ≤ a := ha ▸ by positivity
  have hb0 : 0 ≤ b := hb ▸ by positivity
  have hab : 0 < a + b := by
    rw [← ha, ← hb]
    by_contra h
    apply hz
    have h1 : ‖z.1‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    have h2 : ‖z.2‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    exact Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2)
  clear ha hb
  have key : ∀ s t : ℝ, 0 < s → s < t →
      a * t ^ (-2 * p) + b * t ^ (-2 * q) < a * s ^ (-2 * p) + b * s ^ (-2 * q) := by
    intro s t hs hst
    have h1 : t ^ (-2 * p) < s ^ (-2 * p) := Real.rpow_lt_rpow_of_neg hs hst (by linarith)
    have h2 : t ^ (-2 * q) < s ^ (-2 * q) := Real.rpow_lt_rpow_of_neg hs hst (by linarith)
    rcases ha0.eq_or_lt with h | h
    · subst h
      have : 0 < b := by linarith
      nlinarith
    · nlinarith
  have cont : ContinuousOn (fun s : ℝ => a * s ^ (-2 * p) + b * s ^ (-2 * q)) (Set.Ioi 0) := by
    apply ContinuousOn.add
    · exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx)))
    · exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx)))
  set c := (a + b) ^ (1 / (2 * p)) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos hab _
  have hcp : c ^ (2 * p) = a + b := by
    rw [hc, ← Real.rpow_mul hab.le]; field_simp; simp
  have hs0 : 0 < min 1 c := lt_min one_pos hcpos
  have hs1 : 0 < max 1 c := lt_of_lt_of_le one_pos (le_max_left _ _)
  have low : 1 ≤ a * (min 1 c) ^ (-2 * p) + b * (min 1 c) ^ (-2 * q) := by
    have hle1 : min 1 c ≤ 1 := min_le_left _ _
    have hlec : min 1 c ≤ c := min_le_right _ _
    have e1 : (min 1 c) ^ (-2 * p) ≤ (min 1 c) ^ (-2 * q) :=
      Real.rpow_le_rpow_of_exponent_ge hs0 hle1 (by linarith)
    have e2 : (min 1 c) ^ (2 * p) ≤ a + b := by
      rw [← hcp]; exact Real.rpow_le_rpow hs0.le hlec (by linarith)
    have e3 : (min 1 c) ^ (-2 * p) * (min 1 c) ^ (2 * p) = 1 := by
      rw [← Real.rpow_add hs0]; simp
    have e4 : 0 < (min 1 c) ^ (-2 * p) := Real.rpow_pos_of_pos hs0 _
    nlinarith [mul_le_mul_of_nonneg_left e1 hb0]
  have high : a * (max 1 c) ^ (-2 * p) + b * (max 1 c) ^ (-2 * q) ≤ 1 := by
    have hge1 : 1 ≤ max 1 c := le_max_left _ _
    have hgec : c ≤ max 1 c := le_max_right _ _
    have e1 : (max 1 c) ^ (-2 * q) ≤ (max 1 c) ^ (-2 * p) :=
      Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    have e2 : a + b ≤ (max 1 c) ^ (2 * p) := by
      rw [← hcp]; exact Real.rpow_le_rpow hcpos.le hgec (by linarith)
    have e3 : (max 1 c) ^ (-2 * p) * (max 1 c) ^ (2 * p) = 1 := by
      rw [← Real.rpow_add hs1]; simp
    have e4 : 0 < (max 1 c) ^ (-2 * p) := Real.rpow_pos_of_pos hs1 _
    nlinarith [mul_le_mul_of_nonneg_left e1 hb0]
  have hle : min 1 c ≤ max 1 c := (min_le_left _ _).trans (le_max_left _ _)
  have hsub : Set.Icc (min 1 c) (max 1 c) ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hs0 hx.1
  obtain ⟨s, hsI, hs⟩ := intermediate_value_Icc' hle (cont.mono hsub) ⟨high, low⟩
  have hspos : 0 < s := lt_of_lt_of_le hs0 hsI.1
  refine ⟨s, ⟨hspos, ?_⟩, ?_⟩
  · exact hs
  · rintro t ⟨ht, hteq⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := key t s ht h
      have hs' : a * s ^ (-2 * p) + b * s ^ (-2 * q) = 1 := hs
      linarith
    · have := key s t hspos h
      have hs' : a * s ^ (-2 * p) + b * s ^ (-2 * q) = 1 := hs
      linarith
