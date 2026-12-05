import OMAStatements.S_arxiv_2207_03926
import Mathlib

open OMA.S_arxiv_2207_03926 MeasureTheory Filter Topology

private lemma hasDerivAt_lgumbelCDF (x : ℝ) :
    HasDerivAt lgumbelCDF (lgumbelPDF x) x := by
  unfold lgumbelCDF lgumbelPDF
  have h1 : HasDerivAt (fun t => -Real.exp t) (-Real.exp x) x := (Real.hasDerivAt_exp x).neg
  have h2 : HasDerivAt (fun t => Real.exp (-Real.exp t))
      (Real.exp (-Real.exp x) * (-Real.exp x)) x := h1.exp
  have h3 : HasDerivAt (fun t => 1 - Real.exp (-Real.exp t))
      (0 - Real.exp (-Real.exp x) * (-Real.exp x)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub h2
  have heq : 0 - Real.exp (-Real.exp x) * (-Real.exp x) = Real.exp (x - Real.exp x) := by
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    ring
  rwa [heq] at h3

private lemma lgumbelCDF_tendsto_atBot : Tendsto lgumbelCDF atBot (𝓝 0) := by
  unfold lgumbelCDF
  have h1 : Tendsto (fun x : ℝ => -Real.exp x) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.neg
  have h2 : Tendsto (fun x : ℝ => Real.exp (-Real.exp x)) atBot (𝓝 (Real.exp 0)) :=
    (Real.continuous_exp.continuousAt.tendsto (x := 0)).comp h1
  rw [Real.exp_zero] at h2
  have h3 : Tendsto (fun x : ℝ => (1 : ℝ) - Real.exp (-Real.exp x)) atBot (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub h2
  simpa using h3

private lemma lgumbelCDF_tendsto_atTop : Tendsto lgumbelCDF atTop (𝓝 1) := by
  unfold lgumbelCDF
  have h1 : Tendsto (fun x : ℝ => -Real.exp x) atTop atBot :=
    tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop
  have h2 : Tendsto (fun x : ℝ => Real.exp (-Real.exp x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  simpa using tendsto_const_nhds.sub h2

private lemma lgumbel_Ioc {a b : ℝ} (hab : a ≤ b) :
    lgumbel (Set.Ioc a b) = ENNReal.ofReal (lgumbelCDF b - lgumbelCDF a) := by
  unfold lgumbel
  rw [withDensity_apply _ measurableSet_Ioc]
  have hcont : Continuous lgumbelPDF := by
    unfold lgumbelPDF
    fun_prop
  have hint : IntegrableOn lgumbelPDF (Set.Ioc a b) volume :=
    hcont.integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  rw [← intervalIntegral.integral_of_le hab]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_lgumbelCDF x)
    (hcont.intervalIntegrable a b)]

private lemma lgumbel_Iic (x : ℝ) :
    lgumbel (Set.Iic x) = ENNReal.ofReal (lgumbelCDF x) := by
  have hunion : Set.Iic x = ⋃ n : ℕ, Set.Ioc (x - (n + 1 : ℝ)) x := by
    ext y
    simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_gt (x - y)
      exact ⟨n, by linarith, hy⟩
    · rintro ⟨_, _, hy⟩; exact hy
  have hmono : Monotone (fun n : ℕ => Set.Ioc (x - (n + 1 : ℝ)) x) := by
    intro m n hmn y hy
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨by linarith [hy.1], hy.2⟩
  have ht1 : Tendsto (fun n : ℕ => lgumbel (Set.Ioc (x - (n + 1 : ℝ)) x)) atTop
      (𝓝 (lgumbel (Set.Iic x))) := by
    rw [hunion]
    exact tendsto_measure_iUnion_atTop hmono
  have ht2 : Tendsto (fun n : ℕ => lgumbel (Set.Ioc (x - (n + 1 : ℝ)) x)) atTop
      (𝓝 (ENNReal.ofReal (lgumbelCDF x))) := by
    have heq : (fun n : ℕ => lgumbel (Set.Ioc (x - (n + 1 : ℝ)) x)) =
        (fun n : ℕ => ENNReal.ofReal (lgumbelCDF x - lgumbelCDF (x - (n + 1 : ℝ)))) := by
      funext n
      exact lgumbel_Ioc (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [heq]
    have harg : Tendsto (fun n : ℕ => x - (n + 1 : ℝ)) atTop atBot := by
      have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
      have hneg : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hnat
      have hshift : Tendsto (fun n : ℕ => x + -((n : ℝ) + 1)) atTop atBot :=
        tendsto_atBot_add_const_left atTop x hneg
      simpa [sub_eq_add_neg] using hshift
    have hsub : Tendsto (fun n : ℕ => lgumbelCDF x - lgumbelCDF (x - (n + 1 : ℝ))) atTop
        (𝓝 (lgumbelCDF x - 0)) :=
      tendsto_const_nhds.sub (lgumbelCDF_tendsto_atBot.comp harg)
    rw [sub_zero] at hsub
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
  exact tendsto_nhds_unique ht1 ht2

private lemma lgumbel_Ioi (x : ℝ) :
    lgumbel (Set.Ioi x) = ENNReal.ofReal (Real.exp (-Real.exp x)) := by
  have hunion : Set.Ioi x = ⋃ n : ℕ, Set.Ioc x (x + (n : ℝ)) := by
    ext y
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_ge (y - x)
      exact ⟨n, hy, by linarith⟩
    · rintro ⟨_, hy, _⟩; exact hy
  have hmono : Monotone (fun n : ℕ => Set.Ioc x (x + (n : ℝ))) := by
    intro m n hmn y hy
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨hy.1, by linarith [hy.2]⟩
  have ht1 : Tendsto (fun n : ℕ => lgumbel (Set.Ioc x (x + (n : ℝ)))) atTop
      (𝓝 (lgumbel (Set.Ioi x))) := by
    rw [hunion]
    exact tendsto_measure_iUnion_atTop hmono
  have ht2 : Tendsto (fun n : ℕ => lgumbel (Set.Ioc x (x + (n : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-Real.exp x)))) := by
    have heq : (fun n : ℕ => lgumbel (Set.Ioc x (x + (n : ℝ)))) =
        (fun n : ℕ => ENNReal.ofReal (lgumbelCDF (x + (n : ℝ)) - lgumbelCDF x)) := by
      funext n
      exact lgumbel_Ioc (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [heq]
    have harg : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun n : ℕ => lgumbelCDF (x + (n : ℝ)) - lgumbelCDF x) atTop
        (𝓝 (1 - lgumbelCDF x)) :=
      (lgumbelCDF_tendsto_atTop.comp harg).sub tendsto_const_nhds
    have hval : 1 - lgumbelCDF x = Real.exp (-Real.exp x) := by unfold lgumbelCDF; ring
    rw [hval] at hsub
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
  exact tendsto_nhds_unique ht1 ht2

private lemma lgumbel_Ici (x : ℝ) :
    lgumbel (Set.Ici x) = ENNReal.ofReal (Real.exp (-Real.exp x)) := by
  have hsing : lgumbel ({x} : Set ℝ) = 0 := by
    unfold lgumbel
    rw [withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]
  have hsplit : Set.Ici x = {x} ∪ Set.Ioi x := by
    ext y; simp [le_iff_eq_or_lt]
  have hdisj : Disjoint ({x} : Set ℝ) (Set.Ioi x) :=
    Set.disjoint_singleton_left.mpr (lt_irrefl x)
  rw [hsplit, measure_union hdisj measurableSet_Ioi, hsing, zero_add, lgumbel_Ioi]

private lemma isProb_lgumbel : IsProbabilityMeasure lgumbel := by
  constructor
  have huniv : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := (Set.Iic_union_Ioi).symm
  rw [huniv, measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, lgumbel_Iic, lgumbel_Ioi]
  have h1 : 0 ≤ lgumbelCDF 0 := by
    unfold lgumbelCDF
    have : Real.exp (-Real.exp 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos (0 : ℝ)])
    linarith
  rw [← ENNReal.ofReal_add h1 (Real.exp_pos _).le]
  unfold lgumbelCDF
  ring_nf
  exact ENNReal.ofReal_one

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03926.main := by
  have hprob : IsProbabilityMeasure lgumbel := isProb_lgumbel
  refine ⟨hprob, lgumbel_Iic, lgumbel_Ici, ?_, ?_⟩
  · have hprob_map : IsProbabilityMeasure (lgumbel.map Real.exp) :=
      Measure.isProbabilityMeasure_map Real.continuous_exp.measurable.aemeasurable
    have hprob_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
    refine Measure.ext_of_Iic _ _ fun y => ?_
    rw [Measure.map_apply Real.continuous_exp.measurable measurableSet_Iic]
    rw [← ProbabilityTheory.ofReal_cdf (ProbabilityTheory.expMeasure 1) y,
      ProbabilityTheory.cdf_expMeasure_eq zero_lt_one y]
    by_cases hy : 0 < y
    · have hpre : Real.exp ⁻¹' Set.Iic y = Set.Iic (Real.log y) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic]
        exact (Real.le_log_iff_exp_le hy).symm
      rw [hpre, lgumbel_Iic, if_pos hy.le]
      unfold lgumbelCDF
      rw [Real.exp_log hy, one_mul]
    · have hpre : Real.exp ⁻¹' Set.Iic y = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt (not_lt.mp hy) (Real.exp_pos t)
      rw [hpre, measure_empty]
      split_ifs with hy0
      · have hyz : y = 0 := le_antisymm (not_lt.mp hy) hy0
        subst hyz
        simp
      · simp
  · intro x hx0 hx1
    unfold lgumbelCDF
    have h1x : 1 < 1 / x := (one_lt_div hx0).mpr hx1
    have hlog_pos : 0 < Real.log (1 / x) := Real.log_pos h1x
    rw [Real.exp_log hlog_pos, Real.log_div one_ne_zero hx0.ne', Real.log_one, zero_sub, neg_neg,
      Real.exp_log hx0]
