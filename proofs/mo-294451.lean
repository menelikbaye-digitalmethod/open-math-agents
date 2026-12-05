import OMAStatements.S_mo_294451

namespace OMA.P_mo_294451

open OMA.S_mo_294451 MeasureTheory

variable {F : Type*} [NontriviallyNormedField F]

private lemma det_ne_zero' (g : G F) : (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det (g : Matrix (Fin 2) (Fin 2) F)).mp g.isUnit).ne_zero

/-- Norm of the bottom row. -/
private noncomputable def botNorm (g : G F) : ℝ :=
  max ‖(g : Matrix (Fin 2) (Fin 2) F) 1 0‖ ‖(g : Matrix (Fin 2) (Fin 2) F) 1 1‖

/-- Valuation of `a / d` in an Iwasawa decomposition `g = (a, *; 0, d) k`. -/
private noncomputable def height (g : G F) : ℝ :=
  Real.log ‖(g : Matrix (Fin 2) (Fin 2) F).det‖ - 2 * Real.log (botNorm g)

private noncomputable def twistFactor (r : ℝ) (g : G F) : ℂ :=
  Complex.exp (((r * height g : ℝ) : ℂ) * Complex.I)

private lemma botNorm_pos (g : G F) : 0 < botNorm g := by
  have hd := det_ne_zero' g
  rw [Matrix.det_fin_two] at hd
  by_contra hn
  have h : botNorm g ≤ 0 := not_lt.mp hn
  have h1 : ‖(g : Matrix (Fin 2) (Fin 2) F) 1 0‖ = 0 :=
    le_antisymm ((le_max_left _ _).trans h) (norm_nonneg _)
  have h2 : ‖(g : Matrix (Fin 2) (Fin 2) F) 1 1‖ = 0 :=
    le_antisymm ((le_max_right _ _).trans h) (norm_nonneg _)
  rw [norm_eq_zero] at h1 h2
  apply hd
  rw [h1, h2]
  ring

private lemma bot_mul (b g : G F) (hb : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) (j : Fin 2) :
    ((b * g : G F) : Matrix (Fin 2) (Fin 2) F) 1 j =
      (b : Matrix (Fin 2) (Fin 2) F) 1 1 * (g : Matrix (Fin 2) (Fin 2) F) 1 j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hb]
  ring

private lemma height_bmul (b g : G F) (hb : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    height (b * g) = height g +
      Real.log ‖(b : Matrix (Fin 2) (Fin 2) F) 0 0 / (b : Matrix (Fin 2) (Fin 2) F) 1 1‖ := by
  have hdb := det_ne_zero' b
  rw [Matrix.det_fin_two, hb, mul_zero, sub_zero] at hdb
  have h0 : (b : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := left_ne_zero_of_mul hdb
  have h1 : (b : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := right_ne_zero_of_mul hdb
  have hdg := det_ne_zero' g
  have hbn := botNorm_pos g
  have hbot : botNorm (b * g) = ‖(b : Matrix (Fin 2) (Fin 2) F) 1 1‖ * botNorm g := by
    unfold botNorm
    rw [bot_mul b g hb, bot_mul b g hb, norm_mul, norm_mul,
      mul_max_of_nonneg _ _ (norm_nonneg _)]
  have hdet : ((b * g : G F) : Matrix (Fin 2) (Fin 2) F).det =
      (b : Matrix (Fin 2) (Fin 2) F) 0 0 * (b : Matrix (Fin 2) (Fin 2) F) 1 1 *
        (g : Matrix (Fin 2) (Fin 2) F).det := by
    rw [Units.val_mul, Matrix.det_mul, Matrix.det_fin_two (b : Matrix (Fin 2) (Fin 2) F), hb]
    ring
  unfold height
  rw [hbot, hdet, norm_mul, norm_mul, norm_div,
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr h0) (norm_ne_zero_iff.mpr h1))
      (norm_ne_zero_iff.mpr hdg),
    Real.log_mul (norm_ne_zero_iff.mpr h0) (norm_ne_zero_iff.mpr h1),
    Real.log_mul (norm_ne_zero_iff.mpr h1) hbn.ne',
    Real.log_div (norm_ne_zero_iff.mpr h0) (norm_ne_zero_iff.mpr h1)]
  ring

private lemma one_mem_GLO : (∀ i j, ‖((1 : G F) : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1) ∧
    (∀ i j, ‖(((1 : G F)⁻¹ : G F) : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;>
  · fin_cases i <;> fin_cases j <;> simp

private lemma torusChar_twist (μ : Fˣ →* ℂˣ) (s t : ℝ) (x : F) :
    torusChar μ s x * Complex.exp ((((t - s) * Real.log ‖x‖ : ℝ) : ℂ) * Complex.I) =
      torusChar μ t x := by
  unfold torusChar
  split_ifs with h
  · simp
  · rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

variable [IsUltrametricDist F]

private lemma entry_le (g k : G F) (hk : ∀ i j, ‖(k : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1)
    (j : Fin 2) : ‖((g * k : G F) : Matrix (Fin 2) (Fin 2) F) 1 j‖ ≤ botNorm g := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hk 0 j)).trans (le_max_left _ _)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hk 1 j)).trans (le_max_right _ _)

private lemma botNorm_mul_le (g k : G F) (hk : ∀ i j, ‖(k : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1) :
    botNorm (g * k) ≤ botNorm g :=
  max_le (entry_le g k hk 0) (entry_le g k hk 1)

private lemma normDet_le (k : G F) (hk : ∀ i j, ‖(k : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1) :
    ‖(k : Matrix (Fin 2) (Fin 2) F).det‖ ≤ 1 := by
  rw [Matrix.det_fin_two, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact mul_le_one₀ (hk 0 0) (norm_nonneg _) (hk 1 1)
  · rw [norm_neg, norm_mul]
    exact mul_le_one₀ (hk 0 1) (norm_nonneg _) (hk 1 0)

private lemma normDet_mul_le (g k : G F) (hk : ∀ i j, ‖(k : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1) :
    ‖((g * k : G F) : Matrix (Fin 2) (Fin 2) F).det‖ ≤ ‖(g : Matrix (Fin 2) (Fin 2) F).det‖ := by
  rw [Units.val_mul, Matrix.det_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (normDet_le k hk)

private lemma height_mulO (g k : G F) (hk : ∀ i j, ‖(k : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1)
    (hk' : ∀ i j, ‖((k⁻¹ : G F) : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1) :
    height (g * k) = height g := by
  have e1 : botNorm (g * k) = botNorm g := by
    refine le_antisymm (botNorm_mul_le g k hk) ?_
    have := botNorm_mul_le (g * k) k⁻¹ hk'
    rwa [mul_inv_cancel_right] at this
  have e2 : ‖((g * k : G F) : Matrix (Fin 2) (Fin 2) F).det‖ =
      ‖(g : Matrix (Fin 2) (Fin 2) F).det‖ := by
    refine le_antisymm (normDet_mul_le g k hk) ?_
    have := normDet_mul_le (g * k) k⁻¹ hk'
    rwa [mul_inv_cancel_right] at this
  unfold height
  rw [e1, e2]

private lemma isOpen_GLO : IsOpen {k : G F | (∀ i j, ‖(k : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1) ∧
    (∀ i j, ‖((k⁻¹ : G F) : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1)} := by
  have hb : IsOpen (Metric.closedBall (0 : F) 1) :=
    IsUltrametricDist.isOpen_closedBall (0 : F) one_ne_zero
  rw [Set.ofPred_and]
  refine IsOpen.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have hv : Continuous (fun k : G F => (k : Matrix (Fin 2) (Fin 2) F)) := Units.continuous_val
    have hc : Continuous fun k : G F => (k : Matrix (Fin 2) (Fin 2) F) i j := hv.matrix_elem i j
    simpa [Metric.closedBall, dist_zero_right] using hb.preimage hc
  · simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have hv : Continuous (fun k : G F => ((k⁻¹ : G F) : Matrix (Fin 2) (Fin 2) F)) :=
      Units.continuous_coe_inv
    have hc : Continuous fun k : G F => ((k⁻¹ : G F) : Matrix (Fin 2) (Fin 2) F) i j :=
      hv.matrix_elem i j
    simpa [Metric.closedBall, dist_zero_right] using hb.preimage hc

private lemma transfer (μ : Fˣ →* ℂˣ) (s t : ℝ) (ϖ : F) (n : ℕ)
    (h : ∃ f ∈ Ind μ s, f ≠ 0 ∧ ∀ k ∈ K1 ϖ n, ∀ g : G F, f (g * k) = f g) :
    ∃ f ∈ Ind μ t, f ≠ 0 ∧ ∀ k ∈ K1 ϖ n, ∀ g : G F, f (g * k) = f g := by
  obtain ⟨f, hfI, hf0, hfK⟩ := h
  have hfI' : IsSmooth f ∧ ∀ b g : G F, (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
      f (b * g) = torusChar μ s ((b : Matrix (Fin 2) (Fin 2) F) 0 0 /
        (b : Matrix (Fin 2) (Fin 2) F) 1 1) * f g := hfI
  obtain ⟨⟨U, hU, h1U, hfU⟩, hfb⟩ := hfI'
  have htw : ∀ g k : G F, (∀ i j, ‖(k : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1) →
      (∀ i j, ‖((k⁻¹ : G F) : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1) →
      twistFactor (t - s) (g * k) = twistFactor (t - s) g := by
    intro g k hk hk'
    unfold twistFactor
    rw [height_mulO g k hk hk']
  refine ⟨fun g => f g * twistFactor (t - s) g, ?_, ?_, ?_⟩
  · show IsSmooth _ ∧ _
    refine ⟨⟨U ∩ {k : G F | (∀ i j, ‖(k : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1) ∧
      (∀ i j, ‖((k⁻¹ : G F) : Matrix (Fin 2) (Fin 2) F) i j‖ ≤ 1)},
      hU.inter isOpen_GLO, ⟨h1U, one_mem_GLO⟩, ?_⟩, ?_⟩
    · intro u hu g
      show f (g * u) * twistFactor (t - s) (g * u) = f g * twistFactor (t - s) g
      rw [hfU u hu.1 g, htw g u hu.2.1 hu.2.2]
    · intro b g hb
      show f (b * g) * twistFactor (t - s) (b * g) = _ * (f g * twistFactor (t - s) g)
      rw [hfb b g hb, ← torusChar_twist μ s t]
      unfold twistFactor
      rw [height_bmul b g hb]
      rw [show ((((t - s) * (height g + Real.log ‖(b : Matrix (Fin 2) (Fin 2) F) 0 0 /
          (b : Matrix (Fin 2) (Fin 2) F) 1 1‖) : ℝ)) : ℂ) * Complex.I =
          (((t - s) * height g : ℝ) : ℂ) * Complex.I +
            (((t - s) * Real.log ‖(b : Matrix (Fin 2) (Fin 2) F) 0 0 /
              (b : Matrix (Fin 2) (Fin 2) F) 1 1‖ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add]
      ring
  · intro h0
    apply hf0
    funext g
    have := congrFun h0 g
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with h | h
    · simpa using h
    · exact absurd h (Complex.exp_ne_zero _)
  · intro k hk g
    show f (g * k) * twistFactor (t - s) (g * k) = f g * twistFactor (t - s) g
    rw [hfK k hk g, htw g k hk.1 hk.2.1]

private lemma conductor_const (μ : Fˣ →* ℂˣ) (ϖ : F) (s : ℝ) :
    OMA.S_mo_294451.conductor ϖ (Ind μ s) = OMA.S_mo_294451.conductor ϖ (Ind μ 0) := by
  unfold OMA.S_mo_294451.conductor
  congr 1
  ext n
  exact ⟨transfer μ s 0 ϖ n, transfer μ 0 s ϖ n⟩

end OMA.P_mo_294451

theorem OMA.solution : type_of% @OMA.S_mo_294451.main := by
  intro F _ _ _ ϖ _ _ μ _ _ φ c hφ
  have hconst := OMA.P_mo_294451.conductor_const μ ϖ
  by_cases hc : OMA.S_mo_294451.conductor ϖ (OMA.S_mo_294451.Ind μ 0) = c
  · have e : (fun s => OMA.S_mo_294451.truncate ϖ φ c (OMA.S_mo_294451.Ind μ s)) =
        fun s => φ (OMA.S_mo_294451.Ind μ s) := by
      funext s
      simp [OMA.S_mo_294451.truncate, hconst s, hc]
    rw [e]
    exact hφ
  · have e : (fun s => OMA.S_mo_294451.truncate ϖ φ c (OMA.S_mo_294451.Ind μ s)) =
        fun _ => 0 := by
      funext s
      simp [OMA.S_mo_294451.truncate, hconst s, hc]
    rw [e]
    exact ⟨∅, MeasureTheory.measure_empty, fun _ _ => continuousAt_const⟩
