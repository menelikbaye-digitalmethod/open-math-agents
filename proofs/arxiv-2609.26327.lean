import OMAStatements.S_arxiv_2609_26327

open OMA.S_arxiv_2609_26327 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_26327.main := by
  intro δ β₂ γ₂ α₂ γ₁ β₁ α₁ hδ hβ₂ hγ₂ hα₂ hγ₁
  have hγ : γ₂ ≠ 0 := hγ₂.ne'
  have hβ : β₂ ≠ 0 := hβ₂.ne'
  have hd : δ + 1 / 2 ≠ 0 := by positivity
  have hd2 : 2 * δ + 1 ≠ 0 := by positivity
  have h1 : ∀ M : ℝ, HasDerivAt (fun M : ℝ => M + δ) 1 M := fun M =>
    (hasDerivAt_id M).add_const δ
  have h2 : ∀ C M : ℝ, HasDerivAt (fun M : ℝ => β₂ * M ^ 2 - β₂ * M + γ₂ * C)
      (2 * β₂ * M - β₂) M := fun C M =>
    ((((hasDerivAt_pow 2 M).const_mul β₂).sub ((hasDerivAt_id M).const_mul β₂)).add_const
        (γ₂ * C)).congr_deriv (by simp; ring)
  have h3 : ∀ M : ℝ, HasDerivAt (fun M : ℝ => 2 * β₂ * M - β₂) (2 * β₂) M := fun M =>
    (((hasDerivAt_id M).const_mul (2 * β₂)).sub_const β₂).congr_deriv (by simp)
  -- derivative of `f` in `M`
  have hfM : ∀ C M : ℝ, HasDerivAt (fun M => f δ β₂ γ₂ M C)
      ((β₂ * M ^ 2 - β₂ * M + γ₂ * C) + (M + δ) * (2 * β₂ * M - β₂)) M := fun C M =>
    ((h1 M).mul (h2 C M)).congr_deriv (by ring)
  have hfM' : ∀ C : ℝ, deriv (fun M => f δ β₂ γ₂ M C) =
      fun M => (β₂ * M ^ 2 - β₂ * M + γ₂ * C) + (M + δ) * (2 * β₂ * M - β₂) :=
    fun C => funext fun M => (hfM C M).deriv
  have hfMM : ∀ C M : ℝ, HasDerivAt
      (fun M : ℝ => (β₂ * M ^ 2 - β₂ * M + γ₂ * C) + (M + δ) * (2 * β₂ * M - β₂))
      ((2 * β₂ * M - β₂) + ((2 * β₂ * M - β₂) + (M + δ) * (2 * β₂))) M := fun C M =>
    ((h2 C M).add ((h1 M).mul (h3 M))).congr_deriv (by ring)
  have hfC : ∀ M C : ℝ, HasDerivAt (fun C => f δ β₂ γ₂ M C) ((M + δ) * γ₂) C := fun M C =>
    ((((hasDerivAt_id C).const_mul γ₂).const_add (β₂ * M ^ 2 - β₂ * M)).const_mul
      (M + δ)).congr_deriv (by simp)
  have hH : ∀ M : ℝ, HasDerivAt (H δ β₁ β₂ γ₁ γ₂ α₁ α₂)
      ((β₁ * M - α₂ * M + β₁ * δ + γ₁ * M ^ 2 + δ * γ₁ * M) +
        (M - 1) * (β₁ - α₂ + 2 * γ₁ * M + δ * γ₁) + α₁ * γ₂ / β₂) M := by
    intro M
    have k1 : HasDerivAt (fun M : ℝ => M - 1) 1 M := (hasDerivAt_id M).sub_const 1
    have k2 : HasDerivAt (fun M : ℝ => β₁ * M - α₂ * M + β₁ * δ + γ₁ * M ^ 2 + δ * γ₁ * M)
        (β₁ - α₂ + 2 * γ₁ * M + δ * γ₁) M :=
      ((((((hasDerivAt_id M).const_mul β₁).sub ((hasDerivAt_id M).const_mul α₂)).add_const
        (β₁ * δ)).add ((hasDerivAt_pow 2 M).const_mul γ₁)).add
        ((hasDerivAt_id M).const_mul (δ * γ₁))).congr_deriv (by simp; ring)
    have k3 : HasDerivAt (fun M : ℝ => α₁ * γ₂ * (M + δ) / β₂) (α₁ * γ₂ / β₂) M :=
      ((((hasDerivAt_id M).add_const δ).const_mul (α₁ * γ₂)).div_const β₂).congr_deriv (by simp)
    exact ((k1.mul k2).add k3).congr_deriv (by ring)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold f; field_simp; ring
  · rw [(hfM _ _).deriv]; field_simp; ring
  · rw [(hfC _ _).deriv]; ring
  · positivity
  · rw [hfM', (hfMM _ _).deriv]; ring
  · positivity
  · unfold snBeta; field_simp; ring
  · intro h0 h1
    rw [(hH _).deriv] at h1
    unfold H at h0
    have key : β₁ * (4 * (δ + 1 / 2) ^ 2) = α₂ := by
      linear_combination (-4 : ℝ) * h0 + (4 * (1 / 2 + δ)) * h1
    rw [eq_div_iff (by positivity)]
    exact key
  · unfold H
    constructor
    · intro h
      field_simp at h ⊢
      linarith
    · intro h
      rw [h]; field_simp; ring
