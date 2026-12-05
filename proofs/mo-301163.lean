import OMAStatements.S_mo_301163
open OMA.S_mo_301163 InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private noncomputable def D (U : E →ₗᵢ[ℂ] E) (x y : E) : E →L[ℂ] E :=
  rankOne ℂ (U x) (U y) - rankOne ℂ x y

private lemma reduce_re (U : E →ₗᵢ[ℂ] E) (x : E) :
    D U x x = rankOne ℂ (U x - x) (U x) + rankOne ℂ x (U x - x) := by
  ext w
  simp only [D, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, rankOne_apply,
    inner_sub_left, smul_sub, sub_smul]
  abel

private lemma scale_D (U : E →ₗᵢ[ℂ] E) (c : ℂ) (x : E) :
    D U (c • x) (c • x) = (star c * c) • D U x x := by
  ext w
  simp only [D, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, rankOne_apply,
    map_smul, inner_smul_left, smul_smul, smul_sub]
  change (c * (star c * _) : ℂ) • _ - (c * (star c * _) : ℂ) • _ = _
  congr 1 <;> congr 1 <;> ring

private lemma diag_le (U : E →ₗᵢ[ℂ] E) (η : ℝ) (hη : ∀ x : E, ‖x‖ = 1 → ‖D U x x‖ ≤ η)
    (x : E) : ‖D U x x‖ ≤ ‖x‖^2 * η := by
  by_cases hx0 : x = 0
  · subst x; simp [D]
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let c : ℂ := (‖x‖ : ℝ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact Complex.ofReal_ne_zero.mpr hx.ne'
  let y : E := c⁻¹ • x
  have hy : ‖y‖ = 1 := by
    simp [y, c, norm_smul, abs_of_pos hx, inv_mul_cancel₀ hx.ne']
  have hxy : x = c • y := by simp [y, smul_smul, hc]
  have hnorm : ‖star c * c‖ = ‖x‖^2 := by
    simp [c, norm_mul, pow_two, abs_of_pos hx]
  calc
    ‖D U x x‖ = ‖D U (c • y) (c • y)‖ := congrArg (fun z => ‖D U z z‖) hxy
    _ = ‖x‖^2 * ‖D U y y‖ := by rw [scale_D, norm_smul, hnorm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hη y hy) (sq_nonneg _)

private lemma pol (U : E →ₗᵢ[ℂ] E) (x a : E) :
    (4 : ℂ) • D U x a = (D U (x+a) (x+a) - D U (x-a) (x-a)) +
      Complex.I • (D U (x+Complex.I • a) (x+Complex.I • a) - D U (x-Complex.I • a) (x-Complex.I • a)) := by
  ext w
  simp only [D, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, rankOne_apply, map_add, map_sub, map_smul,
    inner_add_left, inner_sub_left, inner_smul_left, smul_add, smul_sub,
    add_smul, sub_smul, smul_smul, Complex.conj_I]
  match_scalars <;> ring_nf <;> rw [Complex.I_sq] <;> ring

private lemma mixed (U : E →ₗᵢ[ℂ] E) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ x : E, ‖x‖ = 1 → ‖D U x x‖ ≤ η) (x a : E) (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) :
    ‖D U x a‖ ≤ 4 * η := by
  have h (z : E) (hz : ‖z‖ ≤ 2) : ‖D U z z‖ ≤ 4*η := by
    refine (diag_le U η hη z).trans (mul_le_mul_of_nonneg_right ?_ hη0)
    nlinarith [norm_nonneg z]
  have hIp : ‖Complex.I • a‖ = 1 := by simp [norm_smul, ha]
  have h1 := h (x+a) ((norm_add_le x a).trans (by rw [hx,ha]; norm_num))
  have h2 := h (x-a) ((norm_sub_le x a).trans (by rw [hx,ha]; norm_num))
  have h3 := h (x+Complex.I • a) ((norm_add_le x _).trans (by rw [hx,hIp]; norm_num))
  have h4 := h (x-Complex.I • a) ((norm_sub_le x _).trans (by rw [hx,hIp]; norm_num))
  have hh : ‖(4 : ℂ) • D U x a‖ ≤ 16 * η := by
    rw [pol]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have hh1 := norm_sub_le (D U (x+a) (x+a)) (D U (x-a) (x-a))
    have hh2 := norm_sub_le (D U (x+Complex.I • a) (x+Complex.I • a)) (D U (x-Complex.I • a) (x-Complex.I • a))
    linarith
  rw [norm_smul] at hh
  norm_num at hh
  linarith

private lemma anchor (U : E →ₗᵢ[ℂ] E) (x a : E) (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) :
    ‖U x - x‖ ≤ ‖D U x a‖ + ‖U a-a‖ := by
  have hs (y : E) (hy : ‖y‖ = 1) : inner ℂ y y = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hy]; norm_num
  have hu : ‖U a‖ = 1 := by simpa using ha
  have e : U x - x = D U x a (U a) + rankOne ℂ x a (U a-a) := by
    simp only [D, ContinuousLinearMap.sub_apply, rankOne_apply, hs _ hu, inner_sub_right,
      hs _ ha, one_smul, sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa [hu] using (D U x a).le_opNorm (U a)
  · simpa [hx,ha] using (rankOne ℂ x a).le_opNorm (U a-a)

theorem OMA.solution : type_of% @OMA.S_mo_301163.main := by
  intro E _ _ U a ha hA
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,h⟩ := h (ε/4) (by positivity)
    refine ⟨δ,hδ,fun t ht x hx => ?_⟩
    change 2 * ‖D (U t) x x‖ ≤ ε
    have eq : ‖U t x‖ = 1 := by simpa using hx
    rw [reduce_re]
    have hh := norm_add_le (rankOne ℂ (U t x-x) (U t x)) (rankOne ℂ x (U t x-x))
    simp only [norm_rankOne, hx, eq, one_mul, mul_one] at hh
    linarith [h t ht x hx]
  · intro h ε hε
    obtain ⟨d,hd,h⟩ := h (ε/4) (by positivity)
    obtain ⟨b,hb,hA⟩ := hA (ε/2) (by positivity)
    refine ⟨min d b, lt_min hd hb, fun t ht x hx => ?_⟩
    have h1 : ∀ x : E, ‖x‖ = 1 → ‖D (U t) x x‖ ≤ ε/8 := by
      intro x hx
      have hh := h t (lt_of_lt_of_le ht (min_le_left _ _)) x hx
      change 2 * ‖D (U t) x x‖ ≤ _ at hh
      linarith
    have h2 := hA t (lt_of_lt_of_le ht (min_le_right _ _))
    linarith [anchor (U t) x a hx ha, mixed (U t) (by positivity : 0 ≤ ε/8) h1 x a hx ha]
