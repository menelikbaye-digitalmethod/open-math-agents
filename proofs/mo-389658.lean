import OMAStatements.S_mo_389658

open OMA.S_mo_389658 MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

private theorem component_factor (t s : ℝ≥0) (x y : ℝ) (ht : 0 < t) (hs : 0 < s) :
    gaussianPDFReal 0 t x * gaussianPDFReal 0 s (y-x) =
      gaussianPDFReal 0 (t+s) y * gaussianPDFReal (componentMean t s y) (componentVar t s) x := by
  have ht' : 0 < (t : ℝ) := ht
  have hs' : 0 < (s : ℝ) := hs
  have hsum : 0 < (t : ℝ) + s := add_pos ht' hs'
  have hexp : -(x^2)/(2*(t : ℝ)) - (y-x)^2/(2*(s : ℝ)) =
      -(y^2)/(2*((t : ℝ)+s)) -
        (x-(t : ℝ)*y/((t : ℝ)+s))^2/(2*((t : ℝ)*s/((t : ℝ)+s))) := by
    field_simp [ht'.ne', hs'.ne', hsum.ne']
    ring
  have hroot :
      Real.sqrt (2*Real.pi*(t : ℝ)) * Real.sqrt (2*Real.pi*(s : ℝ)) =
      Real.sqrt (2*Real.pi*((t : ℝ)+s)) * Real.sqrt (2*Real.pi*((t : ℝ)*s/((t : ℝ)+s))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hsum.ne']
  simp only [gaussianPDFReal, componentMean, componentVar, sub_zero, NNReal.coe_add,
    NNReal.coe_mul, NNReal.coe_div]
  rw [mul_mul_mul_comm, ← mul_inv, hroot, mul_inv, ← Real.exp_add,
    mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  simp only [sub_eq_add_neg, neg_div] at hexp ⊢
  exact hexp

private theorem posterior_normalized (n : ℕ) (t : Fin n → ℝ≥0) (w : Fin n → ℝ) (s : ℝ≥0)
    (y : ℝ) (ht : ∀ i, 0 < t i) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hs : 0 < s) :
    0 < evidence t w s y ∧
    (∀ i, 0 ≤ hyperWeight t w s y i) ∧ (∑ i, hyperWeight t w s y i) = 1 ∧
    (∀ x, posteriorDensity t w s y x =
      ∑ i, hyperWeight t w s y i * gaussianPDFReal (componentMean (t i) s y) (componentVar (t i) s) x) ∧
    (∫ x, posteriorDensity t w s y x) = 1 := by
  have hwpos : ∃ i, 0 < w i := by
    by_contra! h
    have hz : ∀ i, w i = 0 := fun i => le_antisymm (h i) (hw i)
    simp [hz] at hw₁
  have hev : 0 < evidence t w s y := by
    obtain ⟨i, hi⟩ := hwpos
    apply Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (gaussianPDFReal_nonneg _ _ _))
    exact ⟨i, Finset.mem_univ _, mul_pos hi (gaussianPDFReal_pos _ _ _ (add_pos (ht i) hs).ne')⟩
  have hnorm : (∑ i, hyperWeight t w s y i) = 1 := by
    simp only [hyperWeight, ← Finset.sum_div]
    exact div_self hev.ne'
  have hmix (x : ℝ) : posteriorDensity t w s y x =
      ∑ i, hyperWeight t w s y i * gaussianPDFReal (componentMean (t i) s y) (componentVar (t i) s) x := by
    unfold posteriorDensity hyperWeight
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, component_factor _ _ _ _ (ht i) hs]
    ring
  refine ⟨hev, fun i => div_nonneg
    (mul_nonneg (hw i) (gaussianPDFReal_nonneg _ _ _)) hev.le, hnorm, hmix, ?_⟩
  simp_rw [hmix]
  rw [integral_finsetSum _ (fun i _ => (integrable_gaussianPDFReal _ _).const_mul _)]
  have hv (i : Fin n) : componentVar (t i) s ≠ 0 :=
    (div_pos (mul_pos (ht i) hs) (add_pos (ht i) hs)).ne'
  simp only [integral_const_mul, integral_gaussianPDFReal_eq_one _ (hv _), mul_one]
  exact hnorm

private theorem mixture_variance (n : ℕ) (w m v : Fin n → ℝ) (hw : ∑ i, w i = 1) :
    let μ := ∑ i, w i*m i;
    (∑ i, w i*(v i+(m i)^2)) - μ^2 =
      (∑ i, w i*v i) + ∑ i, w i*(m i-μ)^2 := by
  let μ := ∑ i, w i*m i
  have h (i : Fin n) : w i*(m i-μ)^2 = w i*(m i)^2-(2*μ)*(w i*m i)+w i*μ^2 := by ring
  change _ - μ^2 = (∑ i, w i*v i) + ∑ i, w i*(m i-μ)^2
  simp_rw [h, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hw, one_mul]
  change (∑ i, w i * v i) + (∑ i, w i * (m i)^2) - μ^2 =
    (∑ i, w i * v i) + ((∑ i, w i * (m i)^2) - 2*μ*μ + μ^2)
  ring

private theorem zero_observation (t₁ t₂ s : ℝ≥0) (q : ℝ)
    (ht₁ : 0 < t₁) (ht : t₁ < t₂) (hs : 0 < s) (hq : q < 1) :
    gaussianPDFReal 0 (t₂+s) 0 < gaussianPDFReal 0 (t₁+s) 0 ∧
    (componentVar t₁ s : ℝ) <
      q*(componentVar t₁ s : ℝ) + (1-q)*(componentVar t₂ s : ℝ) := by
  have h₁ : 0 < (t₁ : ℝ) := ht₁
  have h₂ : (t₁ : ℝ) < t₂ := ht
  have hₛ : 0 < (s : ℝ) := hs
  have hvar : (componentVar t₁ s : ℝ) < componentVar t₂ s := by
    simp only [componentVar, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have hp := mul_pos (sub_pos.mpr h₂) (sq_pos_of_pos hₛ)
    nlinarith only [hp]
  constructor
  · simp only [gaussianPDFReal, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      neg_zero, zero_div, Real.exp_zero, mul_one, NNReal.coe_add]
    refine (inv_lt_inv₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_pos.mpr (by positivity))).mpr (Real.sqrt_lt_sqrt (by positivity) ?_)
    exact mul_lt_mul_of_pos_left (add_lt_add_left h₂ _) (by positivity)
  · have hh := mul_pos (sub_pos.mpr hq) (sub_pos.mpr hvar)
    nlinarith only [hh]

theorem OMA.solution : type_of% @OMA.S_mo_389658.main :=
  ⟨component_factor, posterior_normalized, mixture_variance, zero_observation⟩
