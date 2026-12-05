import OMAStatements.S_arxiv_2605_26968

open OMA.S_arxiv_2605_26968 MeasureTheory

noncomputable section

local instance : MeasurableSpace Real.Angle := borel _
local instance : BorelSpace Real.Angle := ⟨rfl⟩

private lemma cos_bounds (y : Real.Angle) : -1 ≤ y.cos ∧ y.cos ≤ 1 := by
  induction y using Real.Angle.induction_on with
  | h y => exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

private lemma poisson_bounds {a : ℝ} (ha : 1 < a) (y : Real.Angle) :
    (a-1)/(a+1) ≤ poisson a y ∧ poisson a y ≤ (a+1)/(a-1) := by
  obtain ⟨hl, hu⟩ := cos_bounds y
  have hap : 0 < a := by linarith
  have den : 0 < a^2+1-2*a*y.cos := by
    nlinarith [mul_nonneg hap.le (sub_nonneg.mpr hu), sq_pos_of_pos (sub_pos.mpr ha)]
  unfold poisson
  constructor
  · apply (div_le_div_iff₀ (by linarith) den).2
    nlinarith [mul_nonneg (mul_nonneg hap.le (sub_nonneg.mpr ha.le)) (show 0 ≤ 1+y.cos by linarith)]
  · apply (div_le_div_iff₀ den (by linarith)).2
    nlinarith [mul_nonneg (mul_nonneg hap.le (show 0 ≤ a+1 by linarith)) (sub_nonneg.mpr hu)]

private lemma avg_bounds (μ : Measure Real.Angle) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 1 < a) (θ : Real.Angle) :
    (a-1)/(a+1) ≤ (∫ x, poisson a (θ+x) ∂μ) ∧
    (∫ x, poisson a (θ+x) ∂μ) ≤ (a+1)/(a-1) := by
  have hc : Continuous (fun x : Real.Angle => poisson a (θ+x)) := by
    unfold poisson
    apply Continuous.div continuous_const
    · exact continuous_const.sub (continuous_const.mul
        (Real.Angle.continuous_cos.comp (continuous_const.add continuous_id)))
    · intro x
      have hu := (cos_bounds (θ+x)).2
      have hap : 0 < a := by linarith
      exact ne_of_gt (show 0 < a^2+1-2*a*(θ+x).cos by
        nlinarith [mul_nonneg hap.le (sub_nonneg.mpr hu), sq_pos_of_pos (sub_pos.mpr ha)])
  have hint : Integrable (fun x => poisson a (θ+x)) μ := by
    apply (integrable_const ((a+1)/(a-1))).mono' hc.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    have hB := poisson_bounds ha (θ+x)
    rw [Real.norm_eq_abs,abs_of_nonneg]
    · exact hB.2
    · exact le_trans (by positivity : 0 ≤ (a-1)/(a+1)) hB.1
  constructor
  · have h := integral_mono (μ := μ) (integrable_const ((a-1)/(a+1))) hint
        (fun x => (poisson_bounds ha (θ+x)).1)
    simpa using h
  · have h := integral_mono (μ := μ) hint (integrable_const ((a+1)/(a-1)))
        (fun x => (poisson_bounds ha (θ+x)).2)
    simpa using h

private lemma height_bounds (μ : Measure Real.Angle) [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (θ : Real.Angle) :
    1-4/t ≤ height μ t θ ∧ height μ t θ ≤ 1+5/t := by
  have upper_mem : 1+5/t ∈ levels μ t θ := by
    let d := 1+5/t
    have hd : 1 < d := by dsimp [d]; linarith [show 0 < 5/t by positivity]
    let a := Real.exp (t*d/2)
    have hx : 0 < t*d/2 := by positivity
    have ha : 1 < a := Real.one_lt_exp_iff.mpr hx
    have hex : t*d/2+1 ≤ a := Real.add_one_le_exp _
    have had : t/2 < a-1 := by nlinarith [mul_lt_mul_of_pos_left hd ht]
    have hh : (a+1)/(a-1) < 1+5/t := by
      apply (div_lt_iff₀ (by linarith : 0 < a-1)).2
      have hl : 2 < 5/t*(a-1) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ ht]
        linarith
      linarith
    exact ⟨by dsimp [d] at hd; linarith, lt_of_le_of_lt (avg_bounds μ ha θ).2 hh⟩
  have low (d : ℝ) (h : d ∈ levels μ t θ) : 1-4/t ≤ d := by
    obtain ⟨hd, hI⟩ := h
    let x := t*d/2
    let a := Real.exp x
    have hx : 0 < x := by dsimp [x]; positivity
    have ha : 1 < a := Real.one_lt_exp_iff.mpr hx
    have hh : (a-1)/(a+1) < d := lt_of_le_of_lt (avg_bounds μ ha θ).1 hI
    have hex : x + 1 ≤ a := Real.add_one_le_exp _
    have frac : x/(2+x) ≤ (a-1)/(a+1) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      nlinarith
    have hxd := (div_lt_iff₀ (by linarith : 0 < 2+x)).1 (lt_of_le_of_lt frac hh)
    dsimp [x] at hxd
    by_contra! hneg
    have ht' : 4/t < 1-d := by linarith
    have htd := (div_lt_iff₀ ht).1 ht'
    nlinarith [mul_lt_mul_of_pos_right htd hd]
  exact ⟨le_csInf ⟨_,upper_mem⟩ low, csInf_le ⟨_,low⟩ upper_mem⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_26968.main := by
  intro μ _ ε hε
  have hp := Real.pi_pos
  let T := 6/(ε*(2*Real.pi))
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T*Real.pi, mul_pos hT hp, ?_⟩
  intro time htime x
  let t := time / Real.pi
  have ht : T ≤ t := (le_div_iff₀ hp).2 htime
  have ht0 := lt_of_lt_of_le hT ht
  have hlarge := (div_le_iff₀ (show 0 < ε*(2*Real.pi) by positivity)).mp ht
  have h5 : 5/t < ε*(2*Real.pi) := (div_lt_iff₀ ht0).2 (by nlinarith)
  have h4 : 4/t ≤ 5/t := div_le_div_of_nonneg_right (by norm_num) ht0.le
  obtain ⟨hl, hu⟩ := height_bounds μ ht0 (Function.invFun (physicalAngle μ t) x)
  rw [abs_lt]
  change -ε < height μ t (Function.invFun (physicalAngle μ t) x) / (2*Real.pi) - 1/(2*Real.pi) ∧
    height μ t (Function.invFun (physicalAngle μ t) x) / (2*Real.pi) - 1/(2*Real.pi) < ε
  constructor <;> rw [← sub_div] <;> first
    | apply (lt_div_iff₀ (by positivity)).2 <;> linarith
    | apply (div_lt_iff₀ (by positivity)).2 <;> linarith

end
