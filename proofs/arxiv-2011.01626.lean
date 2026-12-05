import OMAStatements.S_arxiv_2011_01626

open OMA.S_arxiv_2011_01626

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_01626.main := by
  intro a r₁ r₂ d₁ d₂ hr₁ hr₂ hd₁ hd₂
  let A : ℝ := a
  let C := Real.log (A + 1)
  let K := Real.log ((A + 1) / A)
  let F := fun d : ℕ => Real.log ((A + 1) / (A - d))
  let D := fun r d : ℕ => (r : ℝ) - 1 + K / F d
  have ha : 0 < A := by dsimp [A]; exact_mod_cast (show 0 < a by omega)
  have hK : 0 < K := Real.log_pos ((one_lt_div ha).mpr (by linarith))
  have harg (d : ℕ) (hd : d < a) : 0 < A - d := by
    have : (d : ℝ) < A := by dsimp [A]; exact_mod_cast hd
    linarith
  have hmono (d e : ℕ) (he : e < a) (hde : d < e) : F d < F e := by
    have hD : 0 < A - d := harg d (by omega)
    have hE := harg e he
    have hlt : (d : ℝ) < e := by exact_mod_cast hde
    apply Real.log_lt_log (div_pos (by linarith) hD)
    apply div_lt_div_of_pos_left (by linarith) hE
    linarith
  have hbase (d : ℕ) (hd : d < a) : K ≤ F d := by
    have hzero : F 0 = K := by simp [F, K]
    rcases d.eq_zero_or_pos with rfl | h
    · exact hzero.ge
    · exact hzero ▸ (hmono 0 d hd h).le
  have hF (d : ℕ) (hd : d < a) : 0 < F d := hK.trans_le (hbase d hd)
  have hD (r d : ℕ) (hr : 0 < r) (hd : d < a) : 0 < D r d := by
    dsimp [D]
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr this) (div_pos hK (hF d hd))
  have hformula (r d : ℕ) (hr : 0 < r) (hd : d < a) :
      entropy a r d = C - K / D r d := by
    have hF0 := (hF d hd).ne'
    have hD0 := (hD r d hr hd).ne'
    have hden : 0 < K + ((r : ℝ) - 1) * F d := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      exact add_pos_of_pos_of_nonneg hK (mul_nonneg (sub_nonneg.mpr this) (hF d hd).le)
    change C - (K / (K + ((r : ℝ) - 1) * F d)) ^ 2 * F d -
      (1 - K / (K + ((r : ℝ) - 1) * F d)) ^ 2 / ((r : ℝ) - 1) * K = _
    by_cases h : r = 1
    · subst r
      simp [D, hK.ne', hF0, div_div_eq_mul_div]
    · have hR : ((r : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) < r := by exact_mod_cast (show 1 < r by omega)
        linarith
      have hDEq : D r d = (K + ((r : ℝ) - 1) * F d) / F d := by
        dsimp [D]
        field_simp
        <;> ring
      rw [hDEq]
      field_simp [hden.ne', hR]
      <;> ring
  have horder (r s d e : ℕ) (hrs : r < s) (hd : d < a) (he : e < a) :
      D r d < D s e := by
    have h1 : K / F d ≤ 1 := (div_le_one (hF d hd)).mpr (hbase d hd)
    have h2 : 0 < K / F e := div_pos hK (hF e he)
    have h3 : (r : ℝ) + 1 ≤ s := by exact_mod_cast hrs
    dsimp [D]
    linarith
  rw [hformula r₂ d₂ hr₂ hd₂, hformula r₁ d₁ hr₁ hd₁, sub_le_sub_iff_left]
  rw [div_le_div_iff₀ (hD r₁ d₁ hr₁ hd₁) (hD r₂ d₂ hr₂ hd₂),
    mul_le_mul_iff_right₀ hK]
  rcases lt_trichotomy r₂ r₁ with h | rfl | h
  · simp [h, (horder r₂ r₁ d₂ d₁ h hd₂ hd₁).le]
  · simp only [lt_self_iff_false, true_and, false_or, D, add_le_add_iff_left]
    rw [div_le_div_iff₀ (hF d₂ hd₂) (hF d₁ hd₁), mul_le_mul_iff_right₀ hK]
    constructor
    · intro h
      by_contra! hd
      exact (hmono d₂ d₁ hd₁ hd).not_ge h
    · intro h
      rcases h.eq_or_lt with rfl | h
      · rfl
      · exact (hmono d₁ d₂ hd₂ h).le
  · exact iff_of_false (horder r₁ r₂ d₁ d₂ h hd₁ hd₂).not_ge (by omega)
