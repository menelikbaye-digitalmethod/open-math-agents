import OMAStatements.S_mo_231170

open OMA.S_mo_231170 MeasureTheory Filter Topology AddCircle
open scoped ComplexConjugate

private lemma rightShift_apply (x : l2Z) (k : ℤ) : rightShift x k = x (k - 1) := rfl

private lemma rightShift_iterate_apply (n : ℕ) (x : l2Z) (k : ℤ) :
    (rightShift^[n] x) k = x (k - n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', rightShift_apply, ih, sub_sub, Nat.cast_add, Nat.cast_one,
      add_comm (1 : ℤ) (n : ℤ)]

private lemma part_a :
    stdBasis 0 ∉
      (Submodule.span ℂ (Set.range fun n : ℕ => rightShift^[n] (stdBasis 1))).topologicalClosure := by
  let L : l2Z →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun x => x 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun x => by
        change ‖x 0‖ ≤ 1 * ‖x‖
        simpa using lp.norm_apply_le_norm (by norm_num) x 0)
  have hle :
      (Submodule.span ℂ (Set.range fun n : ℕ => rightShift^[n] (stdBasis 1))).topologicalClosure ≤
        L.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    show (rightShift^[n] (stdBasis 1)) 0 = 0
    rw [rightShift_iterate_apply]
    have hne : -(n : ℤ) ≠ 1 := by omega
    simp [stdBasis, lp.single_apply, Pi.single_eq_of_ne hne]
  intro hmem
  have h0 : L (stdBasis 0) = 0 := hle hmem
  have h1 : L (stdBasis 0) = 1 := by
    change (stdBasis 0) 0 = 1
    simp [stdBasis]
  exact one_ne_zero (h1.symm.trans h0)

/-- Every continuous function on `AddCircle T` is integrable against an `L^1` function,
and if all Fourier coefficients of `h ∈ L^1` vanish then `∫ φ * h = 0` for all `φ ∈ C(𝕋, ℂ)`. -/
private lemma integral_continuous_mul_eq_zero {T : ℝ} [hT : Fact (0 < T)]
    {h : AddCircle T → ℂ} (hh : Integrable h haarAddCircle)
    (hfc : ∀ k : ℤ, fourierCoeff h k = 0) (φ : C(AddCircle T, ℂ)) :
    ∫ t, φ t * h t ∂haarAddCircle = 0 := by
  have hint : ∀ ψ : C(AddCircle T, ℂ), Integrable (fun t => ψ t * h t) haarAddCircle := fun ψ =>
    hh.bdd_mul ψ.continuous.aestronglyMeasurable (ae_of_all _ fun t => ContinuousMap.norm_coe_le_norm ψ t)
  let F : C(AddCircle T, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun ψ => ∫ t, ψ t * h t ∂haarAddCircle
        map_add' := fun ψ₁ ψ₂ => by
          simpa [add_mul] using integral_add (hint ψ₁) (hint ψ₂)
        map_smul' := fun c ψ => by
          simpa [mul_assoc, smul_eq_mul] using integral_const_mul c (fun t => ψ t * h t) }
      (∫ t, ‖h t‖ ∂haarAddCircle) (fun ψ => by
        change ‖∫ t, ψ t * h t ∂haarAddCircle‖ ≤ (∫ t, ‖h t‖ ∂haarAddCircle) * ‖ψ‖
        calc ‖∫ t, ψ t * h t ∂haarAddCircle‖
            ≤ ∫ t, ‖ψ t * h t‖ ∂haarAddCircle := norm_integral_le_integral_norm _
          _ ≤ ∫ t, ‖ψ‖ * ‖h t‖ ∂haarAddCircle := by
              refine integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _)
                (hh.norm.const_mul ‖ψ‖) (ae_of_all _ fun t => ?_)
              dsimp only
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm ψ t) (norm_nonneg _)
          _ = (∫ t, ‖h t‖ ∂haarAddCircle) * ‖ψ‖ := by
              rw [integral_const_mul, mul_comm])
  have hker : F.ker = ⊤ := by
    rw [eq_top_iff, ← span_fourier_closure_eq_top (T := T)]
    refine Submodule.topologicalClosure_minimal _ ?_ F.isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show ∫ t, fourier k t * h t ∂haarAddCircle = 0
    have := hfc (-k)
    simpa [fourierCoeff, smul_eq_mul] using this
  have hmem : φ ∈ F.ker := by rw [hker]; trivial
  exact hmem

/-- Extract a sequence of continuous functions converging a.e. to any `MemLp f 1` function
on a compact space with a finite weakly regular Borel measure. -/
private lemma exists_seq_continuous_tendsto_ae {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [NormalSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopologyEither α E]
    {f : α → E} (hf : MemLp f 1 μ) :
    ∃ φ : ℕ → C(α, E),
      ∀ᵐ t ∂μ, Tendsto (fun n => φ n t) atTop (𝓝 (f t)) := by
  have hdense : DenseRange (ContinuousMap.toLp (E := E) (1 : ENNReal) μ ℝ) :=
    ContinuousMap.toLp_denseRange (p := 1) E μ ℝ (by simp)
  have hex : ∀ n : ℕ, ∃ ψ : C(α, E),
      dist (ContinuousMap.toLp (1 : ENNReal) μ ℝ ψ) (hf.toLp f) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simpa only [dist_comm] using
      Metric.denseRange_iff.mp hdense (hf.toLp f) (1 / ((n : ℝ) + 1)) hpos
  choose u hu using hex
  have htend : Tendsto (fun n => ContinuousMap.toLp (1 : ENNReal) μ ℝ (u n))
      atTop (𝓝 (hf.toLp f)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => lt_of_lt_of_le (hu n) ?_⟩
    exact le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1))
      hN.le
  have hmeas : TendstoInMeasure μ
      (fun n => ((ContinuousMap.toLp (1 : ENNReal) μ ℝ (u n) : Lp E 1 μ) : α → E))
      atTop ((hf.toLp f : Lp E 1 μ) : α → E) :=
    tendstoInMeasure_of_tendsto_Lp htend
  have hmeas' : TendstoInMeasure μ (fun n t => u n t) atTop f :=
    TendstoInMeasure.congr
      (fun n => ContinuousMap.coeFn_toLp μ (u n))
      hf.coeFn_toLp hmeas
  obtain ⟨ns, _, hns⟩ := hmeas'.exists_seq_tendsto_ae
  exact ⟨fun k => u (ns k), hns⟩

private noncomputable def unitSign (z : ℂ) : ℂ :=
  conj z / ((‖z‖ : ℝ) : ℂ)

private lemma norm_unitSign_le_one (z : ℂ) : ‖unitSign z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [unitSign, hz]
  · have hpos : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    simp [unitSign, Complex.norm_real, hpos]

private lemma unitSign_mul_self (z : ℂ) : unitSign z * z = ((‖z‖ : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · simp [unitSign, hz]
  · have hpos : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    dsimp [unitSign]
    rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq,
      Complex.ofReal_mul, mul_div_cancel_left₀ _ hpos]

private noncomputable def clampDisk (z : ℂ) : ℂ :=
  z / ((max (1 : ℝ) ‖z‖ : ℝ) : ℂ)

private lemma continuous_clampDisk : Continuous clampDisk := by
  refine continuous_id.div ?_ (fun z => ?_)
  · exact Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
  · exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne'

private lemma norm_clampDisk_le_one (z : ℂ) : ‖clampDisk z‖ ≤ 1 := by
  have hm : 0 < max (1 : ℝ) ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  simp only [clampDisk, norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le]
  exact (div_le_one hm).mpr (le_max_right 1 _)

private lemma clampDisk_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : clampDisk z = z := by
  simp [clampDisk, max_eq_left hz]

/-- If `h ∈ L^1(𝕋, ℂ)` has all Fourier coefficients equal to `0`, then `h = 0` a.e. -/
private lemma ae_eq_zero_of_fourierCoeff_eq_zero {T : ℝ} [hT : Fact (0 < T)]
    {h : AddCircle T → ℂ} (hh : Integrable h haarAddCircle)
    (hfc : ∀ k : ℤ, fourierCoeff h k = 0) :
    h =ᵐ[haarAddCircle] 0 := by
  have hunitSign_meas : Measurable unitSign :=
    Complex.continuous_conj.measurable.div
      (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable)
  have hb_meas : AEStronglyMeasurable (fun t => unitSign (h t)) haarAddCircle :=
    (hunitSign_meas.comp_aemeasurable hh.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hb_mem : MemLp (fun t => unitSign (h t)) 1 haarAddCircle :=
    MemLp.of_bound hb_meas 1 (ae_of_all _ fun t => norm_unitSign_le_one (h t))
  obtain ⟨φ, hφ⟩ := exists_seq_continuous_tendsto_ae (haarAddCircle (T := T)) hb_mem
  let ψ : ℕ → C(AddCircle T, ℂ) := fun n =>
    ⟨fun t => clampDisk (φ n t), continuous_clampDisk.comp (φ n).continuous⟩
  have hψ_tend : ∀ᵐ t ∂haarAddCircle, Tendsto (fun n => ψ n t * h t) atTop (𝓝 ((‖h t‖ : ℝ) : ℂ)) := by
    filter_upwards [hφ] with t ht
    rw [← unitSign_mul_self (h t)]
    have hq : Tendsto (fun n => clampDisk (φ n t)) atTop (𝓝 (unitSign (h t))) := by
      rw [← clampDisk_of_norm_le_one (norm_unitSign_le_one (h t))]
      exact (continuous_clampDisk.tendsto _).comp ht
    exact hq.mul tendsto_const_nhds
  have hint_lim : Tendsto (fun n => ∫ t, ψ n t * h t ∂haarAddCircle) atTop
      (𝓝 (∫ t, ((‖h t‖ : ℝ) : ℂ) ∂haarAddCircle)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖h t‖)
      (fun n => (ψ n).continuous.aestronglyMeasurable.mul hh.aestronglyMeasurable)
      hh.norm (fun n => ae_of_all _ fun t => ?_) hψ_tend
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_clampDisk_le_one (φ n t))
  have hint_zero : (fun n => ∫ t, ψ n t * h t ∂haarAddCircle) = fun _ => 0 := by
    funext n
    exact integral_continuous_mul_eq_zero hh hfc (ψ n)
  rw [hint_zero] at hint_lim
  have hzeroC : ∫ t, ((‖h t‖ : ℝ) : ℂ) ∂haarAddCircle = 0 :=
    tendsto_nhds_unique hint_lim tendsto_const_nhds
  have hzeroR : ∫ t, ‖h t‖ ∂haarAddCircle = 0 := by
    have h1 := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hh.norm
    exact Complex.ofReal_eq_zero.mp (h1.symm.trans hzeroC)
  have hnorm_ae : (fun t => ‖h t‖) =ᵐ[haarAddCircle] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t => norm_nonneg _) hh.norm).mp hzeroR
  filter_upwards [hnorm_ae] with t ht
  exact norm_eq_zero.mp ht

/-- Submodule of strictly positive-frequency trigonometric polynomials. -/
private noncomputable def posTrigSpan (T : ℝ) : Submodule ℂ C(AddCircle T, ℂ) :=
  Submodule.span ℂ (Set.range fun n : ℕ => fourier (T := T) ((n : ℤ) + 1))

private lemma posTrigSpan_mul {T : ℝ} {P Q : C(AddCircle T, ℂ)}
    (hP : P ∈ posTrigSpan T) (hQ : Q ∈ posTrigSpan T) :
    P * Q ∈ posTrigSpan T := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨m, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨n, rfl⟩
      have hidx : ((m : ℤ) + 1) + ((n : ℤ) + 1) = (((m + n + 1 : ℕ) : ℤ) + 1) := by
        push_cast; ring
      have hmul : fourier (T := T) ((m : ℤ) + 1) * fourier (T := T) ((n : ℤ) + 1) =
          fourier (T := T) (((m + n + 1 : ℕ) : ℤ) + 1) := by
        ext t
        simp only [ContinuousMap.mul_apply, ← fourier_add, hidx]
      rw [hmul]
      exact Submodule.subset_span ⟨m + n + 1, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hx
  · simp
  · intro x y _ _ hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

private lemma posTrigSpan_pow_succ {T : ℝ} {Q : C(AddCircle T, ℂ)}
    (hQ : Q ∈ posTrigSpan T) (j : ℕ) :
    Q ^ (j + 1) ∈ posTrigSpan T := by
  induction j with
  | zero => simpa using hQ
  | succ j ih =>
    rw [pow_succ]
    exact posTrigSpan_mul ih hQ

private lemma integral_posTrigSpan_mul_eq_zero {T : ℝ} [hT : Fact (0 < T)]
    {h₀ : AddCircle T → ℂ} (hh₀ : Integrable h₀ haarAddCircle)
    (hneg : ∀ k : ℤ, k < 0 → fourierCoeff h₀ k = 0)
    {P : C(AddCircle T, ℂ)} (hP : P ∈ posTrigSpan T) :
    ∫ t, P t * h₀ t ∂haarAddCircle = 0 := by
  have hint : ∀ ψ : C(AddCircle T, ℂ), Integrable (fun t => ψ t * h₀ t) haarAddCircle := fun ψ =>
    hh₀.bdd_mul ψ.continuous.aestronglyMeasurable
      (ae_of_all _ fun t => ContinuousMap.norm_coe_le_norm ψ t)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨n, rfl⟩
    have hlt : -((n : ℤ) + 1) < 0 := by omega
    have := hneg (-((n : ℤ) + 1)) hlt
    simpa [fourierCoeff, smul_eq_mul] using this
  · simp
  · intro x y _ _ hx hy
    simpa [add_mul, hx, hy] using integral_add (hint x) (hint y)
  · intro c x _ hx
    have : (fun t => (c • x) t * h₀ t) = fun t => c * (x t * h₀ t) := by
      ext t; simp [mul_assoc]
    rw [this, integral_const_mul, hx, mul_zero]

/-- Elementary Szegő lower bound for strictly positive-frequency trigonometric polynomials. -/
private lemma one_le_integral_exp_neg_re_posTrig {T : ℝ} [hT : Fact (0 < T)]
    {h₀ : AddCircle T → ℂ} (hh₀ : Integrable h₀ haarAddCircle)
    (hzero : fourierCoeff h₀ 0 = 1)
    (hneg : ∀ k : ℤ, k < 0 → fourierCoeff h₀ k = 0)
    {Q : C(AddCircle T, ℂ)} (hQ : Q ∈ posTrigSpan T) :
    1 ≤ ∫ t, Real.exp (-(Q t).re) * ‖h₀ t‖ ∂haarAddCircle := by
  let P : ℕ → C(AddCircle T, ℂ) := fun M =>
    ∑ j ∈ Finset.range (M + 1), (((j.factorial : ℂ)⁻¹) • ((-Q) ^ j))
  have hP_eval : ∀ M t, P M t = ∑ j ∈ Finset.range (M + 1), (-Q t) ^ j / (j.factorial : ℂ) := by
    intro M t
    simp [P, div_eq_inv_mul, smul_eq_mul]
  have hP_int : ∀ M, ∫ t, P M t * h₀ t ∂haarAddCircle = 1 := by
    intro M
    let R : C(AddCircle T, ℂ) :=
      ∑ j ∈ Finset.range M, (((((j + 1).factorial : ℂ)⁻¹) • ((-Q) ^ (j + 1))))
    have hR_mem : R ∈ posTrigSpan T := by
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact posTrigSpan_pow_succ (Submodule.neg_mem _ hQ) j
    have hPR : P M = 1 + R := by
      dsimp [P, R]
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have h1_int : Integrable (fun t => (1 : ℂ) * h₀ t) haarAddCircle := by simpa using hh₀
    have hR_int : Integrable (fun t => R t * h₀ t) haarAddCircle :=
      hh₀.bdd_mul R.continuous.aestronglyMeasurable
        (ae_of_all _ fun t => ContinuousMap.norm_coe_le_norm R t)
    calc ∫ t, P M t * h₀ t ∂haarAddCircle
        = ∫ t, ((1 : ℂ) * h₀ t + R t * h₀ t) ∂haarAddCircle := by
            congr 1; ext t; rw [hPR]; simp [add_mul]
      _ = (∫ t, (1 : ℂ) * h₀ t ∂haarAddCircle) + ∫ t, R t * h₀ t ∂haarAddCircle :=
            integral_add h1_int hR_int
      _ = (∫ t, h₀ t ∂haarAddCircle) + 0 := by
            rw [integral_posTrigSpan_mul_eq_zero hh₀ hneg hR_mem]; simp
      _ = 1 := by
            simpa [fourierCoeff, fourier_zero, smul_eq_mul] using hzero
  have hP_ge : ∀ M, (1 : ℝ) ≤ ∫ t, ‖P M t‖ * ‖h₀ t‖ ∂haarAddCircle := by
    intro M
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖∫ t, P M t * h₀ t ∂haarAddCircle‖ := by rw [hP_int M]
      _ ≤ ∫ t, ‖P M t * h₀ t‖ ∂haarAddCircle := norm_integral_le_integral_norm _
      _ = ∫ t, ‖P M t‖ * ‖h₀ t‖ ∂haarAddCircle := by
            congr 1; ext t; rw [norm_mul]
  have hP_bound : ∀ M t, ‖P M t‖ ≤ Real.exp ‖Q‖ := by
    intro M t
    rw [hP_eval]
    calc ‖∑ j ∈ Finset.range (M + 1), (-Q t) ^ j / (j.factorial : ℂ)‖
        ≤ ∑ j ∈ Finset.range (M + 1), ‖(-Q t) ^ j / (j.factorial : ℂ)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (M + 1), ‖Q t‖ ^ j / (j.factorial : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
      _ ≤ ∑ j ∈ Finset.range (M + 1), ‖Q‖ ^ j / (j.factorial : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            gcongr
            exact ContinuousMap.norm_coe_le_norm Q t
      _ ≤ Real.exp ‖Q‖ := Real.sum_le_exp_of_nonneg (norm_nonneg Q) (M + 1)
  have hP_tend : ∀ t, Tendsto (fun M => ‖P M t‖ * ‖h₀ t‖) atTop
      (𝓝 (Real.exp (-(Q t).re) * ‖h₀ t‖)) := by
    intro t
    have hsum : HasSum (fun j : ℕ => (-Q t) ^ j / (j.factorial : ℂ)) (Complex.exp (-Q t)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (-Q t)
    have ht1 : Tendsto (fun M => P M t) atTop (𝓝 (Complex.exp (-Q t))) := by
      simp_rw [hP_eval]
      exact hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have ht2 : Tendsto (fun M => ‖P M t‖) atTop (𝓝 (Real.exp (-(Q t).re))) := by
      simpa [Complex.norm_exp] using ht1.norm
    exact ht2.mul tendsto_const_nhds
  have hint_tend : Tendsto (fun M => ∫ t, ‖P M t‖ * ‖h₀ t‖ ∂haarAddCircle) atTop
      (𝓝 (∫ t, Real.exp (-(Q t).re) * ‖h₀ t‖ ∂haarAddCircle)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => Real.exp ‖Q‖ * ‖h₀ t‖)
      (fun M => (P M).continuous.norm.aestronglyMeasurable.mul hh₀.norm.aestronglyMeasurable)
      (hh₀.norm.const_mul (Real.exp ‖Q‖)) (fun M => ae_of_all _ fun t => ?_)
      (ae_of_all _ hP_tend)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hP_bound M t) (norm_nonneg _)
  exact ge_of_tendsto hint_tend (Eventually.of_forall hP_ge)

/-- Decompose the real part of any trigonometric polynomial into its mean plus the real part
of a strictly positive-frequency trigonometric polynomial. -/
private lemma exists_posTrigSpan_re_eq {T : ℝ} [hT : Fact (0 < T)]
    {P : C(AddCircle T, ℂ)} (hP : P ∈ Submodule.span ℂ (Set.range (@fourier T))) :
    ∃ (a₀ : ℝ) (Q : C(AddCircle T, ℂ)),
      Q ∈ posTrigSpan T ∧
      (∀ t, (P t).re = a₀ + (Q t).re) ∧
      a₀ = ∫ t, (P t).re ∂haarAddCircle := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hP
  obtain ⟨c, rfl⟩ := hP
  let a₀ : ℝ := (c 0).re
  let Q : C(AddCircle T, ℂ) :=
    c.sum fun k ck =>
      if 0 < k then ck • fourier (T := T) k
      else if k < 0 then (conj ck) • fourier (T := T) (-k)
      else 0
  have hQ_mem : Q ∈ posTrigSpan T := by
    refine Submodule.sum_mem _ fun k _ => ?_
    dsimp only
    split_ifs with hpos hneg
    · refine Submodule.smul_mem _ _ ?_
      have hkeq : k = (((k - 1).toNat : ℤ) + 1) := by omega
      rw [hkeq]
      exact Submodule.subset_span ⟨(k - 1).toNat, rfl⟩
    · refine Submodule.smul_mem _ _ ?_
      have hkeq : -k = (((-k - 1).toNat : ℤ) + 1) := by omega
      rw [hkeq]
      exact Submodule.subset_span ⟨(-k - 1).toNat, rfl⟩
    · exact Submodule.zero_mem _
  have hre : ∀ t, ((c.sum fun k ck => ck • fourier (T := T) k) t).re = a₀ + (Q t).re := by
    intro t
    have hsum_eval : ∀ (f : ℤ → ℂ → C(AddCircle T, ℂ)),
        ((c.sum f) t).re = ∑ k ∈ c.support, (f k (c k) t).re := by
      intro f
      simp [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, Complex.re_sum]
    rw [hsum_eval, hsum_eval]
    by_cases h0 : (0 : ℤ) ∈ c.support
    · rw [← Finset.add_sum_erase _ _ h0]
      have hQ0 : (if (0 : ℤ) < 0 then c 0 • fourier (T := T) 0
          else if (0 : ℤ) < 0 then conj (c 0) • fourier (T := T) (-0) else 0) t = 0 := by simp
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [hQ0, Complex.zero_re, zero_add, ContinuousMap.smul_apply, fourier_zero,
        smul_eq_mul, mul_one, a₀]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkne : k ≠ 0 := Finset.ne_of_mem_erase hk
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hnot : ¬ (0 < k) := by omega
        simp only [hnot, hlt, ↓reduceIte, ContinuousMap.smul_apply, smul_eq_mul, fourier_neg]
        rw [← map_mul, Complex.conj_re]
      · simp only [hgt, ↓reduceIte, ContinuousMap.smul_apply, smul_eq_mul]
    · have hc0 : c 0 = 0 := Finsupp.notMem_support_iff.mp h0
      simp only [a₀, hc0, Complex.zero_re, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkne : k ≠ 0 := fun h => h0 (h ▸ hk)
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hnot : ¬ (0 < k) := by omega
        simp only [hnot, hlt, ↓reduceIte, ContinuousMap.smul_apply, smul_eq_mul, fourier_neg]
        rw [← map_mul, Complex.conj_re]
      · simp only [hgt, ↓reduceIte, ContinuousMap.smul_apply, smul_eq_mul]
  have hQ_int : ∫ t, Q t ∂haarAddCircle = 0 := by
    have h1 : Integrable (fun _ : AddCircle T => (1 : ℂ)) haarAddCircle := integrable_const 1
    have hneg1 : ∀ k : ℤ, k < 0 → fourierCoeff (T := T) (fun _ => (1 : ℂ)) k = 0 := by
      intro k hk
      have hfun : (fun _ : AddCircle T => (1 : ℂ)) = ⇑(fourier (T := T) 0) := by
        ext t; exact fourier_zero.symm
      rw [hfun]
      have := congrFun (fourierCoeff_fourier (T := T) (0 : ℤ)) k
      simpa [Pi.single_apply, hk.ne] using this
    simpa using integral_posTrigSpan_mul_eq_zero h1 hneg1 hQ_mem
  have hQ_re_int : ∫ t, (Q t).re ∂haarAddCircle = 0 := by
    have hintQ : Integrable Q haarAddCircle := Q.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace Q)
    change ∫ t, RCLike.re (Q t) ∂haarAddCircle = 0
    rw [integral_re hintQ, hQ_int, map_zero]
  refine ⟨a₀, Q, hQ_mem, hre, ?_⟩
  have hintQre : Integrable (fun t => (Q t).re) haarAddCircle :=
    (Complex.continuous_re.comp Q.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc a₀ = ∫ _ : AddCircle T, a₀ ∂haarAddCircle := by simp
    _ = (∫ _ : AddCircle T, a₀ ∂haarAddCircle) + ∫ t, (Q t).re ∂haarAddCircle := by
          rw [hQ_re_int, add_zero]
    _ = ∫ t, (a₀ + (Q t).re) ∂haarAddCircle := (integral_add (integrable_const a₀) hintQre).symm
    _ = ∫ t, ((c.sum fun k ck => ck • fourier (T := T) k) t).re ∂haarAddCircle := by
          congr 1; ext t; exact (hre t).symm

/-- Szegő inequality for all real continuous functions `φ : C(AddCircle T, ℝ)`. -/
private lemma exp_integral_le_integral_exp_continuous {T : ℝ} [hT : Fact (0 < T)]
    {h₀ : AddCircle T → ℂ} (hh₀ : Integrable h₀ haarAddCircle)
    (hzero : fourierCoeff h₀ 0 = 1)
    (hneg : ∀ k : ℤ, k < 0 → fourierCoeff h₀ k = 0)
    (φ : C(AddCircle T, ℝ)) :
    Real.exp (∫ t, φ t ∂haarAddCircle) ≤ ∫ t, Real.exp (φ t) * ‖h₀ t‖ ∂haarAddCircle := by
  let m : ℝ := ∫ t, φ t ∂haarAddCircle
  have hε : ∀ ε : ℝ, 0 < ε →
      Real.exp (m - ε) ≤ ∫ t, Real.exp (φ t) * ‖h₀ t‖ ∂haarAddCircle := by
    intro ε hε_pos
    let g : C(AddCircle T, ℂ) :=
      ⟨fun t => ((m - φ t : ℝ) : ℂ),
        Complex.continuous_ofReal.comp (continuous_const.sub φ.continuous)⟩
    have hmem : g ∈ (Submodule.span ℂ (Set.range (@fourier T))).topologicalClosure := by
      rw [span_fourier_closure_eq_top]; trivial
    have hmem' : g ∈ closure ((Submodule.span ℂ (Set.range (@fourier T))) : Set C(AddCircle T, ℂ)) :=
      hmem
    rw [Metric.mem_closure_iff] at hmem'
    obtain ⟨P, hP, hdist⟩ := hmem' (ε / 2) (half_pos hε_pos)
    obtain ⟨a₀, Q, hQ_mem, hre, ha₀⟩ := exists_posTrigSpan_re_eq hP
    have hpt : ∀ t, |(P t).re - (m - φ t)| < ε / 2 := by
      intro t
      have h1 : |(P t).re - (m - φ t)| = |(P t - g t).re| := by simp [g]
      rw [h1]
      calc |(P t - g t).re| ≤ ‖P t - g t‖ := Complex.abs_re_le_norm _
        _ ≤ ‖P - g‖ := ContinuousMap.norm_coe_le_norm (P - g) t
        _ = dist g P := by rw [dist_comm, dist_eq_norm]
        _ < ε / 2 := hdist
    have hφ_int : Integrable (fun t => m - φ t) haarAddCircle :=
      (integrable_const m).sub (φ.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hPre_int : Integrable (fun t => (P t).re) haarAddCircle :=
      (Complex.continuous_re.comp P.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hm_sub : ∫ t, (m - φ t) ∂haarAddCircle = 0 := by
      rw [integral_sub (integrable_const m) (φ.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
      simp [m]
    have ha₀_le : |a₀| ≤ ε / 2 := by
      have : a₀ = ∫ t, ((P t).re - (m - φ t)) ∂haarAddCircle := by
        rw [integral_sub hPre_int hφ_int, hm_sub, sub_zero, ha₀]
      rw [this]
      calc |∫ t, ((P t).re - (m - φ t)) ∂haarAddCircle|
          = ‖∫ t, ((P t).re - (m - φ t)) ∂haarAddCircle‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t, ‖(P t).re - (m - φ t)‖ ∂haarAddCircle := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : AddCircle T, (ε / 2) ∂haarAddCircle := by
            refine integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun t => ?_)
            dsimp only
            rw [Real.norm_eq_abs]
            exact (hpt t).le
        _ = ε / 2 := by simp
    have hQ_bound : ∀ t, -(Q t).re ≤ φ t - m + ε := by
      intro t
      have h1 := hpt t
      rw [hre t] at h1
      have h2 := abs_le.mp ha₀_le
      have h3 := abs_lt.mp h1
      linarith
    have hsz : 1 ≤ ∫ t, Real.exp (-(Q t).re) * ‖h₀ t‖ ∂haarAddCircle :=
      one_le_integral_exp_neg_re_posTrig hh₀ hzero hneg hQ_mem
    have hexp_int : Integrable (fun t => Real.exp (φ t) * ‖h₀ t‖) haarAddCircle := by
      refine hh₀.norm.bdd_mul (c := Real.exp ‖φ‖)
        (Real.continuous_exp.comp φ.continuous).aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (ContinuousMap.norm_coe_le_norm φ t))
    have hmono : ∫ t, Real.exp (-(Q t).re) * ‖h₀ t‖ ∂haarAddCircle ≤
        Real.exp (ε - m) * ∫ t, Real.exp (φ t) * ‖h₀ t‖ ∂haarAddCircle := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg
        (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
        (hexp_int.const_mul _) (ae_of_all _ fun t => ?_)
      dsimp only
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      linarith [hQ_bound t]
    have hcomb : 1 ≤ Real.exp (ε - m) * ∫ t, Real.exp (φ t) * ‖h₀ t‖ ∂haarAddCircle :=
      le_trans hsz hmono
    calc Real.exp (m - ε) = Real.exp (m - ε) * 1 := (mul_one _).symm
      _ ≤ Real.exp (m - ε) * (Real.exp (ε - m) * ∫ t, Real.exp (φ t) * ‖h₀ t‖ ∂haarAddCircle) :=
            mul_le_mul_of_nonneg_left hcomb (Real.exp_pos _).le
      _ = ∫ t, Real.exp (φ t) * ‖h₀ t‖ ∂haarAddCircle := by
            rw [← mul_assoc, ← Real.exp_add]
            simp
  have htend : Tendsto (fun n : ℕ => Real.exp (m - 1 / ((n : ℝ) + 1))) atTop (𝓝 (Real.exp m)) := by
    have h0 : Tendsto (fun n : ℕ => m - 1 / ((n : ℝ) + 1)) atTop (𝓝 (m - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h1 : Tendsto (fun n : ℕ => m - 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by
      rwa [sub_zero] at h0
    exact (Real.continuous_exp.tendsto m).comp h1
  exact le_of_tendsto htend (Eventually.of_forall fun n => hε (1 / ((n : ℝ) + 1)) (by positivity))

/-- Szegő inequality extended to bounded measurable nonnegative functions `0 ≤ φ ≤ B`. -/
private lemma exp_integral_le_integral_exp_bounded {T : ℝ} [hT : Fact (0 < T)]
    {h₀ : AddCircle T → ℂ} (hh₀ : Integrable h₀ haarAddCircle)
    (hzero : fourierCoeff h₀ 0 = 1)
    (hneg : ∀ k : ℤ, k < 0 → fourierCoeff h₀ k = 0)
    {φ : AddCircle T → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hφ_meas : AEStronglyMeasurable φ haarAddCircle)
    (hφ_nonneg : ∀ t, 0 ≤ φ t) (hφ_le : ∀ t, φ t ≤ B) :
    Real.exp (∫ t, φ t ∂haarAddCircle) ≤ ∫ t, Real.exp (φ t) * ‖h₀ t‖ ∂haarAddCircle := by
  have hφ_mem : MemLp φ 1 haarAddCircle :=
    MemLp.of_bound hφ_meas B (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (hφ_nonneg t)]; exact hφ_le t)
  obtain ⟨u, hu⟩ := exists_seq_continuous_tendsto_ae (haarAddCircle (T := T)) hφ_mem
  let v : ℕ → C(AddCircle T, ℝ) := fun k =>
    ⟨fun t => max 0 (min B (u k t)),
      continuous_const.max (continuous_const.min (u k).continuous)⟩
  have hv_nonneg : ∀ k t, 0 ≤ v k t := fun k t => le_max_left 0 _
  have hv_le : ∀ k t, v k t ≤ B := fun k t => max_le hB (min_le_left B _)
  have hv_tend : ∀ᵐ t ∂haarAddCircle, Tendsto (fun k => v k t) atTop (𝓝 (φ t)) := by
    filter_upwards [hu] with t ht
    have hclamp : max 0 (min B (φ t)) = φ t := by
      rw [min_eq_right (hφ_le t), max_eq_right (hφ_nonneg t)]
    have h1 : Tendsto (fun k => max 0 (min B (u k t))) atTop (𝓝 (max 0 (min B (φ t)))) :=
      tendsto_const_nhds.max (tendsto_const_nhds.min ht)
    rwa [hclamp] at h1
  have hlhs : Tendsto (fun k => Real.exp (∫ t, v k t ∂haarAddCircle)) atTop
      (𝓝 (Real.exp (∫ t, φ t ∂haarAddCircle))) := by
    refine (Real.continuous_exp.tendsto _).comp ?_
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun k => (v k).continuous.aestronglyMeasurable) (integrable_const B)
      (fun k => ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (hv_nonneg k t)]; exact hv_le k t)
      hv_tend
  have hrhs : Tendsto (fun k => ∫ t, Real.exp (v k t) * ‖h₀ t‖ ∂haarAddCircle) atTop
      (𝓝 (∫ t, Real.exp (φ t) * ‖h₀ t‖ ∂haarAddCircle)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => Real.exp B * ‖h₀ t‖)
      (fun k => (Real.continuous_exp.comp (v k).continuous).aestronglyMeasurable.mul
        hh₀.norm.aestronglyMeasurable)
      (hh₀.norm.const_mul (Real.exp B))
      (fun k => ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hv_le k t)) (norm_nonneg _))
      (by
        filter_upwards [hv_tend] with t ht
        exact ((Real.continuous_exp.tendsto _).comp ht).mul tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Eventually.of_forall fun k => exp_integral_le_integral_exp_continuous hh₀ hzero hneg (v k))

/-- Multiplication by `fourier n` on `Lp ℂ 2 haarAddCircle`. -/
private noncomputable def mulFourierLp {T : ℝ} [hT : Fact (0 < T)] (n : ℤ)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) : Lp ℂ 2 (haarAddCircle (T := T)) :=
  MemLp.toLp (fun t => fourier (T := T) n t * f t)
    ((Lp.memLp f).norm.mono'
      ((fourier (T := T) n).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (ae_of_all _ fun t => by rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]))

private lemma fourierBasis_repr_mulFourierLp {T : ℝ} [hT : Fact (0 < T)] (n : ℕ)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    rightShift^[n] ((fourierBasis (T := T)).repr f) =
      (fourierBasis (T := T)).repr (mulFourierLp (n : ℤ) f) := by
  ext k
  rw [rightShift_iterate_apply, fourierBasis_repr, fourierBasis_repr]
  have hcoe : (mulFourierLp (n : ℤ) f : AddCircle T → ℂ) =ᵐ[haarAddCircle]
      fun t => fourier (T := T) (n : ℤ) t * f t :=
    MemLp.coeFn_toLp _
  rw [fourierCoeff_congr_ae hcoe]
  simp only [fourierCoeff, smul_eq_mul]
  congr 1; ext t
  have hidx : (-k) + (n : ℤ) = -(k - (n : ℤ)) := by ring
  rw [← mul_assoc, ← fourier_add, hidx]

/-- General Szegő / $H^2(\mathbb{T})$ criterion for forward cyclicity under `rightShift`. -/
private lemma part_b :
    haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∀ f : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)),
      (∀ᵐ t ∂haarAddCircle, f t ≠ 0) →
      ¬ Integrable (fun t => Real.log ‖f t‖) haarAddCircle →
      IsForwardCyclic ((fourierBasis (T := 2 * Real.pi)).repr f) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  intro f hf_ne hf_nlog
  unfold IsForwardCyclic
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  let G : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) := (fourierBasis (T := 2 * Real.pi)).repr.symm g
  have hG_repr : (fourierBasis (T := 2 * Real.pi)).repr G = g :=
    (fourierBasis (T := 2 * Real.pi)).repr.apply_symm_apply g
  let h : AddCircle (2 * Real.pi) → ℂ := fun t => f t * conj (G t)
  have hG_conj_mem : MemLp (fun t => conj (G t)) 2 haarAddCircle :=
    (Lp.memLp G).norm.mono'
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable G))
      (ae_of_all _ fun t => by simp)
  have hh_int : Integrable h haarAddCircle := (Lp.memLp f).integrable_mul hG_conj_mem
  have hfc_nonpos : ∀ k : ℤ, k ≤ 0 → fourierCoeff h k = 0 := by
    intro k hk
    let n : ℕ := (-k).toNat
    have hkn : -k = (n : ℤ) := by omega
    have horth : inner ℂ (rightShift^[n] ((fourierBasis (T := 2 * Real.pi)).repr f)) g = 0 := by
      have hmem : rightShift^[n] ((fourierBasis (T := 2 * Real.pi)).repr f) ∈
          Submodule.span ℂ (Set.range fun m : ℕ =>
            rightShift^[m] ((fourierBasis (T := 2 * Real.pi)).repr f)) :=
        Submodule.subset_span ⟨n, rfl⟩
      exact (Submodule.mem_orthogonal _ _).mp hg _ hmem
    rw [fourierBasis_repr_mulFourierLp, ← hG_repr, LinearIsometryEquiv.inner_map_map,
      L2.inner_def] at horth
    have hcoe : (mulFourierLp (n : ℤ) f : AddCircle (2 * Real.pi) → ℂ) =ᵐ[haarAddCircle]
        fun t => fourier (T := 2 * Real.pi) (n : ℤ) t * f t :=
      MemLp.coeFn_toLp _
    have horth' : ∫ t, conj (fourier (T := 2 * Real.pi) (n : ℤ) t * f t) * G t ∂haarAddCircle = 0 := by
      rw [← horth]
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with t ht
      rw [ht, RCLike.inner_apply']
    have hconj : conj (∫ t, conj (fourier (T := 2 * Real.pi) (n : ℤ) t * f t) * G t ∂haarAddCircle) = 0 := by
      rw [horth', map_zero]
    rw [← integral_conj] at hconj
    rw [← hconj]
    simp only [fourierCoeff, smul_eq_mul, hkn]
    congr 1; ext t
    simp [h, map_mul, mul_assoc]
  have hh_zero : h =ᵐ[haarAddCircle] 0 := by
    by_contra hne
    have hex_nz : ∃ k : ℤ, fourierCoeff h k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (ae_eq_zero_of_fourierCoeff_eq_zero hh_int hall)
    have hex_pos : ∃ m : ℕ, fourierCoeff h ((m : ℤ) + 1) ≠ 0 := by
      obtain ⟨k, hk⟩ := hex_nz
      have hkpos : 0 < k := by
        by_contra hle
        exact hk (hfc_nonpos k (by omega))
      refine ⟨(k - 1).toNat, ?_⟩
      have : (((k - 1).toNat : ℤ) + 1) = k := by omega
      rwa [this]
    classical
    let m₀ : ℕ := Nat.find hex_pos
    let m : ℤ := (m₀ : ℤ) + 1
    let a : ℂ := fourierCoeff h m
    have ha_ne : a ≠ 0 := Nat.find_spec hex_pos
    let h₀ : AddCircle (2 * Real.pi) → ℂ := fun t => a⁻¹ * (fourier (-m) t * h t)
    have hh₀_int : Integrable h₀ haarAddCircle :=
      (hh_int.fourier_smul (-m)).const_mul a⁻¹
    have hh₀_zero : fourierCoeff h₀ 0 = 1 := by
      simp only [fourierCoeff, neg_zero, fourier_zero, smul_eq_mul, one_mul, h₀]
      rw [integral_const_mul]
      exact inv_mul_cancel₀ ha_ne
    have hh₀_neg : ∀ k : ℤ, k < 0 → fourierCoeff h₀ k = 0 := by
      intro k hk
      have heq : fourierCoeff h₀ k = a⁻¹ * fourierCoeff h (k + m) := by
        simp only [fourierCoeff, smul_eq_mul, h₀]
        rw [← integral_const_mul]
        congr 1; ext t
        have hidx : (-k) + (-m) = -(k + m) := by ring
        calc fourier (-k) t * (a⁻¹ * (fourier (-m) t * h t))
            = a⁻¹ * ((fourier (-k) t * fourier (-m) t) * h t) := by ring
          _ = a⁻¹ * (fourier (-(k + m)) t * h t) := by rw [← fourier_add, hidx]
      rw [heq]
      by_cases hkm : k + m ≤ 0
      · rw [hfc_nonpos (k + m) hkm, mul_zero]
      · have hlt : (k + m - 1).toNat < m₀ := by omega
        have hkm_eq : (((k + m - 1).toNat : ℤ) + 1) = k + m := by omega
        have h0 := Nat.find_min hex_pos hlt
        push Not at h0
        rw [hkm_eq] at h0
        rw [h0, mul_zero]
    have hh₀_norm : ∀ t, ‖h₀ t‖ = ‖a‖⁻¹ * (‖f t‖ * ‖G t‖) := by
      intro t
      simp only [h₀, h, norm_mul, norm_inv, fourier_apply, Circle.norm_coe, one_mul,
        Complex.norm_conj]
    have hdom_int : Integrable (fun t => (1 + ‖f t‖) * ‖G t‖) haarAddCircle := by
      have h1 : MemLp (fun t => (1 : ℝ) + ‖f t‖) 2 haarAddCircle :=
        (memLp_const (1 : ℝ)).add (Lp.memLp f).norm
      exact h1.integrable_mul (Lp.memLp G).norm
    let M : ℝ := ‖a‖⁻¹ * ∫ t, (1 + ‖f t‖) * ‖G t‖ ∂haarAddCircle
    have hM_nonneg : 0 ≤ M := by
      refine mul_nonneg (inv_nonneg.mpr (norm_nonneg a)) ?_
      exact integral_nonneg fun t => mul_nonneg (by positivity) (norm_nonneg _)
    let φ : ℕ → AddCircle (2 * Real.pi) → ℝ := fun n t =>
      max 0 (min (n : ℝ) (-Real.log ‖f t‖))
    have hφ_meas : ∀ n, AEStronglyMeasurable (φ n) haarAddCircle := fun n =>
      (aemeasurable_const.max
        (aemeasurable_const.min
          (Real.measurable_log.comp_aemeasurable (Lp.aestronglyMeasurable f).norm.aemeasurable).neg)).aestronglyMeasurable
    have hφ_int_le : ∀ n : ℕ, ∫ t, φ n t ∂haarAddCircle ≤ Real.log (M + 1) := by
      intro n
      have hsz := exp_integral_le_integral_exp_bounded hh₀_int hh₀_zero hh₀_neg
        (Nat.cast_nonneg n) (hφ_meas n) (fun t => le_max_left 0 _)
        (fun t => max_le (Nat.cast_nonneg n) (min_le_left _ _))
      have hbound : ∫ t, Real.exp (φ n t) * ‖h₀ t‖ ∂haarAddCircle ≤ M := by
        dsimp [M]
        rw [← integral_const_mul]
        refine integral_mono_ae ?_ (hdom_int.const_mul ‖a‖⁻¹) ?_
        · refine hh₀_int.norm.bdd_mul (c := Real.exp (n : ℝ))
            (Real.continuous_exp.comp_aestronglyMeasurable (hφ_meas n))
            (ae_of_all _ fun t => ?_)
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (max_le (Nat.cast_nonneg n) (min_le_left _ _))
        · filter_upwards [hf_ne] with t ht
          rw [hh₀_norm t]
          have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr ht
          have hkey : Real.exp (φ n t) * ‖f t‖ ≤ 1 + ‖f t‖ := by
            by_cases h1 : 1 ≤ ‖f t‖
            · have hlog : 0 ≤ Real.log ‖f t‖ := Real.log_nonneg h1
              have hφ0 : φ n t = 0 := max_eq_left (le_trans (min_le_right _ _) (by linarith))
              rw [hφ0, Real.exp_zero, one_mul]
              linarith
            · push Not at h1
              have hle : φ n t ≤ -Real.log ‖f t‖ :=
                max_le (by linarith [Real.log_neg hpos h1]) (min_le_right _ _)
              calc Real.exp (φ n t) * ‖f t‖
                  ≤ Real.exp (-Real.log ‖f t‖) * ‖f t‖ :=
                      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle) hpos.le
                _ = ‖f t‖⁻¹ * ‖f t‖ := by rw [Real.exp_neg, Real.exp_log hpos]
                _ = 1 := inv_mul_cancel₀ hpos.ne'
                _ ≤ 1 + ‖f t‖ := by linarith
          calc Real.exp (φ n t) * (‖a‖⁻¹ * (‖f t‖ * ‖G t‖))
              = ‖a‖⁻¹ * ((Real.exp (φ n t) * ‖f t‖) * ‖G t‖) := by ring
            _ ≤ ‖a‖⁻¹ * ((1 + ‖f t‖) * ‖G t‖) := by
                gcongr
      have hexp_le : Real.exp (∫ t, φ n t ∂haarAddCircle) ≤ M + 1 := by linarith
      exact (Real.le_log_iff_exp_le (by linarith)).mpr hexp_le
    let Lneg : AddCircle (2 * Real.pi) → ℝ := fun t => max 0 (-Real.log ‖f t‖)
    have hLneg_meas : AEMeasurable Lneg haarAddCircle :=
      aemeasurable_const.max
        (Real.measurable_log.comp_aemeasurable (Lp.aestronglyMeasurable f).norm.aemeasurable).neg
    have hLneg_eq : ∀ t, ENNReal.ofReal (Lneg t) = ⨆ n : ℕ, ENNReal.ofReal (φ n t) := by
      intro t
      refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (max_le_max_left 0 (min_le_right _ _)))
      obtain ⟨N, hN⟩ := exists_nat_ge (Lneg t)
      refine le_trans ?_ (le_iSup (fun n : ℕ => ENNReal.ofReal (φ n t)) N)
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [φ, Lneg] at hN ⊢
      by_cases hneg_log : -Real.log ‖f t‖ ≤ 0
      · simp [max_eq_left hneg_log]
      · push Not at hneg_log
        have hleN : -Real.log ‖f t‖ ≤ (N : ℝ) := by
          rwa [max_eq_right hneg_log.le] at hN
        rw [min_eq_right hleN]
    have hLneg_fin : ∫⁻ t, ENNReal.ofReal (Lneg t) ∂haarAddCircle < ⊤ := by
      have hmono : ∀ᵐ t ∂haarAddCircle, Monotone fun n : ℕ => ENNReal.ofReal (φ n t) :=
        ae_of_all _ fun t m n hmn =>
          ENNReal.ofReal_le_ofReal (max_le_max_left 0 (min_le_min_right _ (by exact_mod_cast hmn)))
      have hlint : ∫⁻ t, ENNReal.ofReal (Lneg t) ∂haarAddCircle =
          ⨆ n : ℕ, ∫⁻ t, ENNReal.ofReal (φ n t) ∂haarAddCircle := by
        simp_rw [hLneg_eq]
        exact lintegral_iSup' (fun n => (hφ_meas n).aemeasurable.ennreal_ofReal) hmono
      rw [hlint]
      refine lt_of_le_of_lt (b := ENNReal.ofReal (Real.log (M + 1)))
        (iSup_le fun n => ?_) ENNReal.ofReal_lt_top
      have hφ_int : Integrable (φ n) haarAddCircle :=
        (MemLp.of_bound (hφ_meas n) (n : ℝ) (ae_of_all _ fun t => by
          rw [Real.norm_of_nonneg (le_max_left 0 _)]
          exact max_le (Nat.cast_nonneg n) (min_le_left _ _))).integrable le_rfl
      rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ fun t => le_max_left 0 _)]
      exact ENNReal.ofReal_le_ofReal (hφ_int_le n)
    have hLneg_int : Integrable Lneg haarAddCircle := by
      refine ⟨hLneg_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => le_max_left 0 _)]
      exact hLneg_fin
    let Lpos : AddCircle (2 * Real.pi) → ℝ := fun t => max 0 (Real.log ‖f t‖)
    have hLpos_int : Integrable Lpos haarAddCircle := by
      have hf1 : Integrable (fun t => ‖f t‖) haarAddCircle :=
        ((Lp.memLp f).integrable one_le_two).norm
      refine hf1.mono'
        (aemeasurable_const.max
          (Real.measurable_log.comp_aemeasurable (Lp.aestronglyMeasurable f).norm.aemeasurable)).aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_of_nonneg (le_max_left 0 _)]
      refine max_le (norm_nonneg _) ?_
      by_cases ht : ‖f t‖ = 0
      · simp [ht]
      · have hpos : 0 < ‖f t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)
        linarith [Real.log_le_sub_one_of_pos hpos]
    have hlog_eq : (fun t => Real.log ‖f t‖) = fun t => Lpos t - Lneg t := by
      funext t
      dsimp [Lpos, Lneg]
      rcases le_total 0 (Real.log ‖f t‖) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
      · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
    rw [hlog_eq] at hf_nlog
    exact hf_nlog (hLpos_int.sub hLneg_int)
  have hG_zero_ae : (G : AddCircle (2 * Real.pi) → ℂ) =ᵐ[haarAddCircle] 0 := by
    filter_upwards [hf_ne, hh_zero] with t hft hht
    have hconj0 : conj (G t) = 0 := (mul_eq_zero.mp hht).resolve_left hft
    exact (map_eq_zero (starRingEnd ℂ)).mp hconj0
  have hG_zero : G = 0 := Lp.ext (hG_zero_ae.trans (Lp.coeFn_zero ℂ 2 haarAddCircle).symm)
  rw [← hG_repr, hG_zero, map_zero]

/-- Explicit witness `expInvSqCircle` satisfies all hypotheses of `part_b`. -/
private lemma part_c :
    haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ c : l2Z,
      (∀ k : ℤ, c k = fourierCoeff (T := 2 * Real.pi) expInvSqCircle k) ∧
      IsForwardCyclic c := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmeas_real : Measurable expInvSqReal := by
    unfold expInvSqReal
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((measurable_const.div (measurable_id.pow_const 2)).neg))
  have hbound_real : ∀ θ : ℝ, ‖expInvSqReal θ‖ ≤ 1 := by
    intro θ
    unfold expInvSqReal
    split_ifs with h0
    · simp
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have : 0 ≤ 1 / θ ^ 2 := by positivity
      linarith
  have hmem_Ioc : MemLp expInvSqReal 2 (volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi))) :=
    MemLp.of_bound hmeas_real.aestronglyMeasurable 1 (ae_of_all _ hbound_real)
  have hmem_liftIoc : MemLp (AddCircle.liftIoc (2 * Real.pi) 0 expInvSqReal) 2 haarAddCircle :=
    hmem_Ioc.memLp_liftIoc.haarAddCircle
  have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) 0
  have hvol_zero : (volume : Measure (AddCircle (2 * Real.pi))) {0} = 0 := by
    rw [← hmp.measure_preimage (MeasurableSet.singleton (0 : AddCircle (2 * Real.pi))).nullMeasurableSet,
      Measure.restrict_apply (MeasurableSet.preimage (MeasurableSet.singleton 0) hmp.measurable)]
    have hsub : (((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' {0}) ∩ Set.Ioc 0 (0 + 2 * Real.pi) ⊆
        {2 * Real.pi} := by
      rintro x ⟨hx0, hx1, hx2⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, AddCircle.coe_eq_zero_iff] at hx0
      obtain ⟨n, hn⟩ := hx0
      rw [zsmul_eq_mul] at hn
      have hpos : (0 : ℝ) < (n : ℝ) := by nlinarith [Real.two_pi_pos]
      have hle : (n : ℝ) ≤ 1 := by nlinarith [Real.two_pi_pos]
      have hn1 : n = 1 := by
        have h1 : (0 : ℤ) < n := by exact_mod_cast hpos
        have h2 : n ≤ 1 := by exact_mod_cast hle
        omega
      simp [Set.mem_singleton_iff, ← hn, hn1]
    exact measure_mono_null hsub (by simp)
  have hhaar_zero : (haarAddCircle (T := 2 * Real.pi)) {0} = 0 := by
    have hsmul : ENNReal.ofReal (2 * Real.pi) * (haarAddCircle (T := 2 * Real.pi)) {0} = 0 := by
      simpa [AddCircle.volume_eq_smul_haarAddCircle] using hvol_zero
    exact (mul_eq_zero.mp hsmul).resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hae_ne_zero : ∀ᵐ t : AddCircle (2 * Real.pi) ∂haarAddCircle, t ≠ 0 := by
    rw [ae_iff]
    have hset : {t : AddCircle (2 * Real.pi) | ¬ t ≠ 0} = {0} := by ext t; simp
    rw [hset]
    exact hhaar_zero
  have hae_eq : AddCircle.liftIoc (2 * Real.pi) 0 expInvSqReal =ᵐ[haarAddCircle] expInvSqCircle := by
    filter_upwards [hae_ne_zero] with t ht
    exact AddCircle.liftIoc_eq_liftIco_of_ne ht
  have hmem : MemLp expInvSqCircle 2 haarAddCircle := hmem_liftIoc.ae_eq hae_eq
  let F : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) := hmem.toLp expInvSqCircle
  refine ⟨(fourierBasis (T := 2 * Real.pi)).repr F, ?_, ?_⟩
  · intro k
    rw [fourierBasis_repr]
    exact congrFun (fourierCoeff_congr_ae hmem.coeFn_toLp) k
  · refine part_b F ?_ ?_
    · filter_upwards [hmem.coeFn_toLp, hae_ne_zero] with t ht hne
      rw [ht]
      unfold expInvSqCircle
      let x := AddCircle.equivIco (2 * Real.pi) 0 t
      have hx_mem : x.1 ∈ Set.Ico 0 (2 * Real.pi) := by simpa using x.2
      have hx_eq : (x.1 : AddCircle (2 * Real.pi)) = t := by
        simp [x]
      rw [← hx_eq, AddCircle.liftIco_zero_coe_apply hx_mem]
      have hx_ne : x.1 ≠ 0 := by
        intro h0
        apply hne
        rw [← hx_eq, h0, QuotientAddGroup.mk_zero]
      simp [expInvSqReal, hx_ne]
    · intro hint
      have hint_circ : Integrable (fun t => Real.log ‖expInvSqCircle t‖) haarAddCircle :=
        hint.congr (by filter_upwards [hmem.coeFn_toLp] with t ht; rw [ht])
      have hint_vol : Integrable (fun t => Real.log ‖expInvSqCircle t‖) volume := by
        rw [AddCircle.volume_eq_smul_haarAddCircle]
        exact hint_circ.smul_measure ENNReal.ofReal_ne_top
      have hint_Ioc : Integrable (fun θ : ℝ => Real.log ‖expInvSqCircle (θ : AddCircle (2 * Real.pi))‖)
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
        have hcomp := hmp.integrable_comp_of_integrable hint_vol
        rw [zero_add] at hcomp
        exact hcomp
      have hint_invsq : IntegrableOn (fun θ : ℝ => (1 : ℝ) / θ ^ 2)
          (Set.Ioo 0 (2 * Real.pi)) volume := by
        have hint_Ioo : Integrable (fun θ : ℝ => -Real.log ‖expInvSqCircle (θ : AddCircle (2 * Real.pi))‖)
            (volume.restrict (Set.Ioo 0 (2 * Real.pi))) :=
          (IntegrableOn.mono_set hint_Ioc Set.Ioo_subset_Ioc_self).neg
        refine hint_Ioo.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        have hmem_Ico : θ ∈ Set.Ico 0 (2 * Real.pi) := ⟨hθ.1.le, hθ.2⟩
        rw [show expInvSqCircle (θ : AddCircle (2 * Real.pi)) = expInvSqReal θ from
          AddCircle.liftIco_zero_coe_apply hmem_Ico]
        simp only [expInvSqReal, hθ.1.ne', ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, neg_neg]
      let I : ℝ := ∫ θ in Set.Ioo 0 (2 * Real.pi), (1 : ℝ) / θ ^ 2
      let η : ℝ := min 1 (1 / (4 * (max I 0 + 1)))
      have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
      have hη_le1 : η ≤ 1 := min_le_left _ _
      have hη_lt2pi : η < 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hsub : Set.Ioo (η / 2) η ⊆ Set.Ioo 0 (2 * Real.pi) := fun θ hθ =>
        ⟨by linarith [hθ.1], lt_trans hθ.2 hη_lt2pi⟩
      have hle_I : ∫ θ in Set.Ioo (η / 2) η, (1 : ℝ) / η ^ 2 ≤ I := by
        calc ∫ θ in Set.Ioo (η / 2) η, (1 : ℝ) / η ^ 2
            ≤ ∫ θ in Set.Ioo (η / 2) η, (1 : ℝ) / θ ^ 2 := by
              refine setIntegral_mono_on (integrableOn_const (by simp))
                (hint_invsq.mono_set hsub) measurableSet_Ioo fun θ hθ => ?_
              have hθ_pos : 0 < θ := by linarith [hθ.1]
              exact one_div_le_one_div_of_le (sq_pos_of_pos hθ_pos)
                (sq_le_sq' (by linarith) hθ.2.le)
          _ ≤ I := setIntegral_mono_set hint_invsq
                (ae_of_all _ fun θ => by positivity) (Eventually.of_forall hsub)
      have hconst : ∫ θ in Set.Ioo (η / 2) η, (1 : ℝ) / η ^ 2 = 1 / (2 * η) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        field_simp
        ring
      rw [hconst] at hle_I
      have hη_le2 : η ≤ 1 / (4 * (max I 0 + 1)) := min_le_right _ _
      have hbig : 2 * (max I 0 + 1) ≤ 1 / (2 * η) := by
        rw [le_div_iff₀ (by positivity)]
        have hpos_den : (0 : ℝ) < 4 * (max I 0 + 1) := by positivity
        have hmul := (le_div_iff₀ hpos_den).mp hη_le2
        linarith
      linarith [le_max_left I 0, le_max_right I 0]

theorem OMA.solution : type_of% @OMA.S_mo_231170.main :=
  ⟨part_a, part_b, part_c⟩
