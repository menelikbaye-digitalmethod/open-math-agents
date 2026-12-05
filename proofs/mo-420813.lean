import OMAStatements.S_mo_420813

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ProbabilityTheory Topology

namespace OMA.S_mo_420813

private theorem integrable_bound {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) (c : ℝ)
    (hb : ∀ᵐ ω ∂P, |f ω| ≤ c) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable c (by simpa [Real.norm_eq_abs] using hb)

/-- The real and imaginary parts of the centered Gaussian characteristic function. -/
private theorem integral_gaussian_trig {v : ℝ≥0} (a : ℝ) :
    (∫ x, Real.cos (a * x) ∂gaussianReal 0 v) = Real.exp (-(v : ℝ) * a ^ 2 / 2) ∧
    (∫ x, Real.sin (a * x) ∂gaussianReal 0 v) = 0 := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp (↑(a * x) * Complex.I)
  have fi : Integrable f (gaussianReal 0 v) := by
    refine Integrable.of_bound (show Continuous f by unfold f; fun_prop).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun x ↦ by simp [f, Complex.norm_exp]
  have hc : (∫ x, f x ∂gaussianReal 0 v) =
      (Real.exp (-(v : ℝ) * a ^ 2 / 2) : ℂ) := by
    simp only [f, Complex.ofReal_mul]
    rw [← charFun_apply_real, charFun_gaussianReal]
    push_cast
    simp [neg_div, neg_mul]
  constructor
  · have h := congrArg (RCLike.re : ℂ → ℝ) hc
    rw [← integral_re fi] at h
    simpa only [f, RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] using h
  · have h := congrArg (RCLike.im : ℂ → ℝ) hc
    rw [← integral_im fi] at h
    simpa only [f, RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] using h

private noncomputable def sineProcess {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (c : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (((t : ℝ) - c) / 2) * Real.sin (B t ω)

private theorem sineProcess_martingale {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {B : ℝ≥0 → Ω → ℝ} (hB : FilteredBrownian P F B) (c : ℝ) :
    Martingale (sineProcess B c) F P := by
  have hsm (t : ℝ≥0) : Measurable[F t] (B t) := (hB.adapted t).measurable
  refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · exact ((Real.continuous_sin.measurable.comp (hsm t)).const_mul _).stronglyMeasurable
  -- Expand the sine addition formula and condition on the past.
  let d : Ω → ℝ := B t - B s
  let f : Ω → ℝ := fun ω ↦ Real.sin (B s ω)
  let g : Ω → ℝ := fun ω ↦ Real.cos (B s ω)
  let u : Ω → ℝ := fun ω ↦ Real.cos (d ω)
  let z : Ω → ℝ := fun ω ↦ Real.sin (d ω)
  have hd : Measurable d := ((hsm t).mono (F.le t) le_rfl).sub ((hsm s).mono (F.le s) le_rfl)
  have hf : StronglyMeasurable[F s] f := (Real.continuous_sin.measurable.comp (hsm s)).stronglyMeasurable
  have hg : StronglyMeasurable[F s] g := (Real.continuous_cos.measurable.comp (hsm s)).stronglyMeasurable
  have hu : Integrable u P := integrable_bound (Real.continuous_cos.measurable.comp hd).aemeasurable 1
    (Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _)
  have hz : Integrable z P := integrable_bound (Real.continuous_sin.measurable.comp hd).aemeasurable 1
    (Eventually.of_forall fun _ ↦ Real.abs_sin_le_one _)
  have hprod₁ : Integrable (f * u) P := integrable_bound
    (((hf.measurable.mono (F.le s) le_rfl).mul (Real.continuous_cos.measurable.comp hd)).aemeasurable)
    1 (Eventually.of_forall fun ω ↦ by
      change |Real.sin (B s ω) * Real.cos (d ω)| ≤ 1
      simpa [abs_mul] using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one)
  have hprod₂ : Integrable (g * z) P := integrable_bound
    (((hg.measurable.mono (F.le s) le_rfl).mul (Real.continuous_sin.measurable.comp hd)).aemeasurable)
    1 (Eventually.of_forall fun ω ↦ by
      change |Real.cos (B s ω) * Real.sin (d ω)| ≤ 1
      simpa [abs_mul] using mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one)
  have hv : nndist (t : ℝ) (s : ℝ) = t - s := by
    apply NNReal.eq
    rw [← dist_nndist, Real.dist_eq, NNReal.coe_sub hst, abs_of_nonneg]
    exact sub_nonneg.mpr hst
  have hLaw : HasLaw d (gaussianReal 0 (t - s)) P := hv ▸ hB.brownian.hasLaw_sub t s
  have eu : (∫ ω, u ω ∂P) = Real.exp (-((t : ℝ) - s) / 2) := by
    rw [show u = Real.cos ∘ d from rfl, hLaw.integral_comp Real.continuous_cos.aestronglyMeasurable]
    simpa [NNReal.coe_sub hst] using (integral_gaussian_trig (v := t - s) 1).1
  have ez : (∫ ω, z ω ∂P) = 0 := by
    rw [show z = Real.sin ∘ d from rfl, hLaw.integral_comp Real.continuous_sin.aestronglyMeasurable]
    simpa using (integral_gaussian_trig (v := t - s) 1).2
  have hdm : Measurable[MeasurableSpace.comap d (inferInstance : MeasurableSpace ℝ)] d :=
    Measurable.of_comap_le le_rfl
  have hcu : P[u | F s] =ᵐ[P] fun _ ↦ ∫ ω, u ω ∂P := condExp_indep_eq hd.comap_le (F.le s)
    (Real.continuous_cos.measurable.comp hdm).stronglyMeasurable (hB.indep_increment s t hst)
  have hcz : P[z | F s] =ᵐ[P] fun _ ↦ ∫ ω, z ω ∂P := condExp_indep_eq hd.comap_le (F.le s)
    (Real.continuous_sin.measurable.comp hdm).stronglyMeasurable (hB.indep_increment s t hst)
  have he : (fun ω ↦ Real.sin (B t ω)) = f * u + g * z := by
    funext ω
    have hd' : B t ω = B s ω + d ω := by dsimp [d]; ring
    change Real.sin (B t ω) = Real.sin (B s ω) * Real.cos (d ω) +
      Real.cos (B s ω) * Real.sin (d ω)
    conv_lhs => rw [hd', Real.sin_add]
  have hcond : P[(fun ω ↦ Real.sin (B t ω)) | F s] =ᵐ[P]
      fun ω ↦ f ω * Real.exp (-((t : ℝ) - s) / 2) := by
    rw [he]
    filter_upwards [condExp_add hprod₁ hprod₂ (F s),
      condExp_mul_of_stronglyMeasurable_left hf hprod₁ hu,
      condExp_mul_of_stronglyMeasurable_left hg hprod₂ hz, hcu, hcz] with ω h₁ h₂ h₃ h₄ h₅
    simp only [Pi.add_apply, Pi.mul_apply] at h₁ h₂ h₃
    rw [h₁, h₂, h₃, h₄, h₅, eu, ez, mul_zero, add_zero]
  change P[Real.exp (((t : ℝ) - c) / 2) • (fun ω ↦ Real.sin (B t ω)) | F s] =ᵐ[P] _
  filter_upwards [condExp_smul (Real.exp (((t : ℝ) - c) / 2))
    (fun ω ↦ Real.sin (B t ω)) (F s), hcond] with ω h₁ h₂
  rw [h₁]
  simp only [Pi.smul_apply, smul_eq_mul, h₂, sineProcess]
  calc
    _ = (Real.exp (((t : ℝ) - c) / 2) * Real.exp (-((t : ℝ) - s) / 2)) * f ω := by ring
    _ = _ := by rw [← Real.exp_add, show ((t : ℝ) - c) / 2 + (-((t : ℝ) - s) / 2) =
      ((s : ℝ) - c) / 2 by ring]


/-- The bounded stopping time obtained by rounding upwards on a mesh of size `1 / (n+1)`. -/
private noncomputable def roundTime (H x : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  min H ((⌈((n : ℝ≥0) + 1) * x⌉₊ : ℝ≥0) / ((n : ℝ≥0) + 1))

private theorem roundTime_tendsto (H x : ℝ≥0) (hx : x ≤ H) :
    Tendsto (roundTime H x) atTop (𝓝 x) := by
  apply NNReal.tendsto_coe.1
  have hlim : Tendsto (fun n : ℕ ↦ (x : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x : ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro n
    have hp : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
    exact NNReal.coe_le_coe.mpr (le_min hx ((le_div_iff₀ hp).2 (by
      rw [mul_comm]; exact Nat.le_ceil _)))
  · intro n
    have hp : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
    have hv : roundTime H x n ≤ x + 1 / ((n : ℝ≥0) + 1) := by
      refine (min_le_right _ _).trans ((div_le_iff₀ hp).2 ?_)
      conv_rhs => rw [add_mul, div_mul_cancel₀ _ hp.ne', mul_comm x]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    exact_mod_cast hv

private theorem roundTime_stopping {Ω : Type*} {m : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 m} {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ)
    (H : ℝ≥0) (hb : ∀ ω, σ ω ≤ H) (n : ℕ) :
    IsStoppingTime F (fun ω ↦ (roundTime H ((σ ω).untopD 0) n : WithTop ℝ≥0)) := by
  intro t
  by_cases ht : H ≤ t
  · have hset : {ω | (roundTime H ((σ ω).untopD 0) n : WithTop ℝ≥0) ≤ ↑t} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true, WithTop.coe_le_coe]
      exact (min_le_left _ _).trans ht
    rw [hset]
    exact MeasurableSet.univ
  · let q : ℝ≥0 := (n : ℝ≥0) + 1
    let k : ℕ := ⌊t * q⌋₊
    have hq : 0 < q := by dsimp [q]; positivity
    have hkt : (k : ℝ≥0) / q ≤ t :=
      (div_le_iff₀ hq).2 (Nat.floor_le (by positivity))
    have hset : {ω | (roundTime H ((σ ω).untopD 0) n : WithTop ℝ≥0) ≤ ↑t} =
        {ω | σ ω ≤ ↑((k : ℝ≥0) / q)} := by
      ext ω
      have hfin : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hb ω)
      have hcoe : (↑((σ ω).untopD (0 : ℝ≥0)) : WithTop ℝ≥0) = σ ω := by
        cases h : σ ω
        · exact (hfin h).elim
        · rfl
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, roundTime, min_le_iff, ht, false_or]
      change ((⌈q * (σ ω).untopD 0⌉₊ : ℝ≥0) / q ≤ t) ↔ _
      conv_rhs => rw [← hcoe, WithTop.coe_le_coe]
      rw [div_le_iff₀ hq, le_div_iff₀ hq]
      rw [← Nat.le_floor_iff (by positivity : 0 ≤ t * q), Nat.ceil_le, mul_comm q]
    rw [hset]
    exact F.mono hkt _ (hσ (↑((k : ℝ≥0) / q)))

private theorem untopA_of_coe (t : ℝ≥0) : (t : WithTop ℝ≥0).untopA = t := by
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
  rfl

private theorem sineProcess_bound {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (c : ℝ)
    {H t : ℝ≥0} (ht : t ≤ H) (ω : Ω) :
    |sineProcess B c t ω| ≤ Real.exp (((H : ℝ) - c) / 2) := by
  have ht' : (t : ℝ) ≤ (H : ℝ) := NNReal.coe_le_coe.mpr ht
  rw [sineProcess, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _)).trans
    (Real.exp_le_exp.mpr (by linarith))

/-- Optional sampling on the rounded times, followed by bounded convergence. -/
private theorem mean_sine_at_bounded_time {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {B : ℝ≥0 → Ω → ℝ} (hB : FilteredBrownian P F B) (c : ℝ)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ)
    {H : ℝ≥0} (hb : ∀ ω, σ ω ≤ H) :
    Integrable (stoppedValue (sineProcess B c) σ) P ∧
      (∫ ω, stoppedValue (sineProcess B c) σ ω ∂P) = 0 := by
  let M := sineProcess B c
  have hM := sineProcess_martingale hB c
  let ρ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := roundTime H ((σ ω).untopD 0) n
  let C := Real.exp (((H : ℝ) - c) / 2)
  have hρ (n : ℕ) : IsStoppingTime F (ρ n) := roundTime_stopping hσ H hb n
  have hρb (n : ℕ) (ω : Ω) : ρ n ω ≤ (H : WithTop ℝ≥0) :=
    WithTop.coe_le_coe.mpr (min_le_left _ _)
  have hρc (n : ℕ) : (range (ρ n)).Countable := by
    refine (countable_range (fun k : ℕ ↦
      (↑(min H ((k : ℝ≥0) / ((n : ℝ≥0) + 1))) : WithTop ℝ≥0))).mono ?_
    rintro y ⟨ω, rfl⟩
    exact ⟨⌈((n : ℝ≥0) + 1) * (σ ω).untopD 0⌉₊, rfl⟩
  have ha (n : ℕ) := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
    (hρ n) (hρb n) (hρc n)
  have hm (n : ℕ) : AEStronglyMeasurable (stoppedValue M (ρ n)) P :=
    have hm' : StronglyMeasurable[(hρ n).measurableSpace]
        (P[M H | (hρ n).measurableSpace]) := stronglyMeasurable_condExp
    (hm'.mono (hρ n).measurableSpace_le).aestronglyMeasurable.congr (ha n).symm
  have hint : (∫ ω, M H ω ∂P) = 0 := by
    have he := integral_congr_ae (hM.condExp_ae_eq (show (0 : ℝ≥0) ≤ H by positivity))
    rw [integral_condExp (F.le 0)] at he
    rw [he]
    have hz : M 0 =ᵐ[P] fun _ ↦ 0 :=
      hB.brownian.eval_zero_ae_eq_zero.mono fun ω hω ↦ by simp [M, sineProcess, hω]
    rw [integral_congr_ae hz, integral_zero]
  have hn (n : ℕ) : (∫ ω, stoppedValue M (ρ n) ω ∂P) = 0 := by
    rw [integral_congr_ae (ha n), integral_condExp (hρ n).measurableSpace_le, hint]
  have hpath : ∀ᵐ ω ∂P, Tendsto (fun n ↦ stoppedValue M (ρ n) ω) atTop
      (𝓝 (stoppedValue M σ ω)) := by
    filter_upwards [hB.brownian.cont] with ω hω
    have hfin : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hb ω)
    have hcoe : (↑((σ ω).untopD (0 : ℝ≥0)) : WithTop ℝ≥0) = σ ω := by
      cases h : σ ω
      · exact (hfin h).elim
      · rfl
    have hcont : Continuous (fun t ↦ M t ω) := by
      unfold M sineProcess
      exact (Real.continuous_exp.comp ((NNReal.continuous_coe.sub continuous_const).div_const 2)).mul
        (Real.continuous_sin.comp hω)
    have h := hcont.continuousAt.tendsto.comp
      (roundTime_tendsto H ((σ ω).untopD 0) (WithTop.coe_le_coe.mp (hcoe ▸ hb ω)))
    have hval : (σ ω).untopA = (σ ω).untopD 0 := by
      cases he : σ ω
      · exact (hfin he).elim
      · rw [untopA_of_coe]; rfl
    change Tendsto (fun n ↦ M (roundTime H ((σ ω).untopD 0) n) ω) atTop
      (𝓝 (M (σ ω).untopA ω))
    rw [hval]
    exact h
  have hdom (n : ℕ) : ∀ᵐ ω ∂P, ‖stoppedValue M (ρ n) ω‖ ≤ C :=
    Eventually.of_forall fun ω ↦ by
      change |sineProcess B c (roundTime H ((σ ω).untopD 0) n) ω| ≤ C
      exact sineProcess_bound B c (min_le_left H _) ω
  have hlim := tendsto_integral_of_dominated_convergence (fun _ ↦ C) hm
    (integrable_const C) hdom hpath
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hm hpath) C
    (Eventually.of_forall fun ω ↦ ?_), ?_⟩
  · have hfin : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hb ω)
    cases he : σ ω with
    | top => exact (hfin he).elim
    | coe t =>
      have ht : t ≤ H := WithTop.coe_le_coe.mp (he ▸ hb ω)
      change |M (σ ω).untopA ω| ≤ C
      rw [he, untopA_of_coe]
      exact sineProcess_bound B c ht ω
  · have hzero : Tendsto (fun n ↦ ∫ ω, stoppedValue M (ρ n) ω ∂P) atTop (𝓝 0) := by
      simp only [hn]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hzero


private theorem abs_exp_sub_one_of_le_half {r : ℝ} (hr : r ≤ 1 / 2) :
    |Real.exp r - 1| ≤ 2 * |r| := by
  by_cases h : |r| ≤ 1
  · exact Real.abs_exp_sub_one_le h
  · have hr' : r ≤ 0 := by
      by_contra h'
      rw [abs_of_nonneg (le_of_not_ge h')] at h
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hr'))]
    linarith [Real.exp_pos r]

/-- A sine test for any embedding with finite time variance. -/
private theorem mean_sine_bound {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {B : ℝ≥0 → Ω → ℝ} (hB : FilteredBrownian P F B)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hτ2 : MemLp (duration τ) 2 P)
    (hstop : AEMeasurable (stoppedValue B τ) P) {a : ℝ} (ha : 0 < a) :
    |∫ ω, Real.sin (stoppedValue B τ ω) ∂P| ≤
      (1 + Real.exp (1 / 2)) * ((variance (duration τ) P / a + a) / 2) := by
  -- The cutoff keeps the exponential factor bounded independently of the mean.
  let c : ℝ := ∫ ω, duration τ ω ∂P
  have hc : 0 ≤ c := integral_nonneg fun ω ↦ NNReal.coe_nonneg ((τ ω).untopD 0)
  let H : ℝ≥0 := ⟨c + 1, by positivity⟩
  let σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) H
  let f : Ω → ℝ := fun ω ↦ Real.sin (stoppedValue B τ ω)
  let g := stoppedValue (sineProcess B c) σ
  let K := 1 + Real.exp (1 / 2)
  have hK : 1 ≤ K := by dsimp [K]; linarith [Real.exp_pos (1 / 2)]
  have hg := mean_sine_at_bounded_time hB c (hτ.min_const H)
    (fun ω ↦ show σ ω ≤ (H : WithTop ℝ≥0) from min_le_right _ _)
  have hf : Integrable f P := integrable_bound (Real.continuous_sin.measurable.comp_aemeasurable hstop)
    1 (Eventually.of_forall fun _ ↦ Real.abs_sin_le_one _)
  have hd : MemLp (fun ω ↦ duration τ ω - c) 2 P := hτ2.sub (memLp_const c)
  have hd1 : Integrable (fun ω ↦ |duration τ ω - c|) P := by
    simpa only [Real.norm_eq_abs] using hd.norm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hb : ∀ᵐ ω ∂P, |f ω - g ω| ≤ K * |duration τ ω - c| := by
    filter_upwards [hfin] with ω hω
    cases he : τ ω with
    | top => exact (hω he).elim
    | coe t =>
      have hd' : duration τ ω = (t : ℝ) := by unfold duration; rw [he]; rfl
      by_cases ht : t ≤ H
      · have ht' : (t : ℝ) ≤ c + 1 := NNReal.coe_le_coe.mpr ht
        have hs : σ ω = (t : WithTop ℝ≥0) := by
          change min (τ ω) (H : WithTop ℝ≥0) = _
          rw [he]
          exact min_eq_left (WithTop.coe_le_coe.mpr ht)
        simp only [f, g, stoppedValue, he, hs, sineProcess, hd', untopA_of_coe]
        change |Real.sin (B t ω) - Real.exp (((t : ℝ) - c) / 2) * Real.sin (B t ω)| ≤ _
        rw [← one_sub_mul, abs_mul, abs_sub_comm (1 : ℝ)]
        refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
        refine (abs_exp_sub_one_of_le_half (by linarith : ((t : ℝ) - c) / 2 ≤ 1 / 2)).trans ?_
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc
          _ = |(t : ℝ) - c| := by ring
          _ ≤ _ := le_mul_of_one_le_left (abs_nonneg _) hK
      · have ht' : c + 1 < (t : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_not_ge ht)
        have hs : σ ω = (H : WithTop ℝ≥0) := by
          change min (τ ω) (H : WithTop ℝ≥0) = _
          rw [he]
          exact min_eq_right (WithTop.coe_le_coe.mpr (le_of_lt (lt_of_not_ge ht)))
        simp only [f, g, stoppedValue, he, hs, hd', untopA_of_coe]
        change |Real.sin (B t ω) - sineProcess B c H ω| ≤ _
        have hg' := sineProcess_bound B c (show H ≤ H from le_rfl) ω
        change |sineProcess B c H ω| ≤ Real.exp ((c + 1 - c) / 2) at hg'
        rw [show (c + 1 - c) / 2 = (1 : ℝ) / 2 by ring] at hg'
        calc
          _ ≤ |Real.sin (B t ω)| + |sineProcess B c H ω| := abs_sub _ _
          _ ≤ K := add_le_add (Real.abs_sin_le_one _) hg'
          _ ≤ _ := le_mul_of_one_le_right (by linarith) (by
            rw [abs_of_pos (by linarith : 0 < (t : ℝ) - c)]; linarith)
  have hcomp : |∫ ω, f ω ∂P| ≤ K * ∫ ω, |duration τ ω - c| ∂P := by
    have hh := norm_integral_le_of_norm_le (f := fun ω ↦ f ω - g ω) (hd1.const_mul K)
      (by simpa only [Real.norm_eq_abs] using hb)
    have hg0 : (∫ ω, g ω ∂P) = 0 := hg.2
    rwa [Real.norm_eq_abs, integral_sub hf hg.1, hg0, sub_zero, integral_const_mul] at hh
  refine hcomp.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  -- Young's inequality lets us use a variance bound directly.
  have hsq := hd.integrable_sq
  have hh : (∫ ω, |duration τ ω - c| ∂P) ≤
      ∫ ω, (((duration τ ω - c) ^ 2 / a) + a) / 2 ∂P := by
    refine integral_mono hd1 (((hsq.div_const a).add (integrable_const a)).div_const 2) ?_
    intro ω
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    apply (sub_le_iff_le_add).1
    apply (le_div_iff₀ ha).2
    change (|duration τ ω - c| * 2 - a) * a ≤ (duration τ ω - c) ^ 2
    nlinarith [sq_nonneg (|duration τ ω - c| - a), sq_abs (duration τ ω - c)]
  rwa [integral_div, integral_add (hsq.div_const a) (integrable_const a),
    integral_div, integral_const, probReal_univ, one_smul, ← variance_eq_integral hτ2.aemeasurable]
    at hh

private noncomputable def normal : Measure ℝ := gaussianReal 0 1

private noncomputable def shift (x : ℝ) : ℝ := (Real.cos x - Real.exp (-1 / 2)) / 2

private noncomputable def perturbed (e x : ℝ) : ℝ := x + e * shift x

private theorem shift_continuous : Continuous shift := by unfold shift; fun_prop

private theorem shift_bound (x : ℝ) : |shift x| ≤ 1 := by
  have hex : Real.exp (-1 / 2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  rw [shift, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
  exact (abs_sub _ _).trans (by
    rw [abs_of_pos (Real.exp_pos _)]; linarith [Real.abs_cos_le_one x])

private theorem perturbed_continuous (e : ℝ) : Continuous (perturbed e) :=
  continuous_id.add (continuous_const.mul shift_continuous)

private theorem normal_mean_cos : (∫ x, Real.cos x ∂normal) = Real.exp (-1 / 2) := by
  simpa [normal] using (integral_gaussian_trig (v := 1) 1).1

private theorem normal_mean_sin : (∫ x, Real.sin x ∂normal) = 0 := by
  simpa [normal] using (integral_gaussian_trig (v := 1) 1).2

private theorem perturbation_centered (e : ℝ) :
    (∫ x, perturbed e x ∂normal) = 0 := by
  have : IsProbabilityMeasure normal := by unfold normal; infer_instance
  have hid : Integrable (fun x : ℝ ↦ x) normal :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
  have hcos : Integrable Real.cos normal := integrable_bound
    Real.continuous_cos.measurable.aemeasurable 1 (Eventually.of_forall Real.abs_cos_le_one)
  have hshift : Integrable shift normal :=
    (hcos.sub (integrable_const _)).div_const 2
  unfold perturbed
  rw [integral_add hid (hshift.const_mul e), integral_const_mul]
  have h₀ : (∫ x, x ∂normal) = 0 := integral_id_gaussianReal
  have h₁ : (∫ x, shift x ∂normal) = 0 := by
    unfold shift
    rw [integral_div, integral_sub hcos (integrable_const _), normal_mean_cos,
      integral_const, probReal_univ, one_smul, sub_self, zero_div]
  simp [h₀, h₁]

private theorem perturbation_memLp (e : ℝ) : MemLp (perturbed e) 2 normal := by
  have : IsProbabilityMeasure normal := by unfold normal; infer_instance
  have hshift : MemLp shift 2 normal := MemLp.of_bound shift_continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using shift_bound x)
  exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).add (hshift.const_mul e)

private noncomputable def sineMean (e : ℝ) : ℝ :=
  ∫ x, Real.sin (perturbed e x) ∂normal

private theorem sineMean_zero : sineMean 0 = 0 := by
  simpa only [sineMean, perturbed, zero_mul, add_zero] using normal_mean_sin

private theorem sineMean_deriv : ∃ d : ℝ, 0 < d ∧ HasDerivAt sineMean d 0 := by
  have : IsProbabilityMeasure normal := by unfold normal; infer_instance
  let f (e x : ℝ) := Real.sin (perturbed e x)
  let f' (e x : ℝ) := Real.cos (perturbed e x) * shift x
  have ha (e : ℝ) : Continuous (f e) := Real.continuous_sin.comp (perturbed_continuous e)
  have ha' (e : ℝ) : Continuous (f' e) :=
    (Real.continuous_cos.comp (perturbed_continuous e)).mul shift_continuous
  have hb (e x : ℝ) : ‖f' e x‖ ≤ 1 := by
    simp only [f', Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (shift_bound x)).trans (Real.abs_cos_le_one _)
  have hh (x e : ℝ) : HasDerivAt (fun t ↦ f t x) (f' e x) e := by
    have h := (hasDerivAt_const e x).add ((hasDerivAt_id e).mul_const (shift x))
    simpa only [f, f', perturbed, id_eq, one_mul, zero_add, Pi.add_apply] using h.sin
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := normal) (s := (univ : Set ℝ)) (x₀ := 0) (F := f) (F' := f')
    (bound := fun _ ↦ (1 : ℝ)) univ_mem
    (Eventually.of_forall fun e ↦ (ha e).aestronglyMeasurable)
    (integrable_bound (ha 0).measurable.aemeasurable 1
      (Eventually.of_forall fun _ ↦ Real.abs_sin_le_one _))
    (ha' 0).aestronglyMeasurable
    (Eventually.of_forall fun x e _ ↦ hb e x) (integrable_const 1)
    (Eventually.of_forall fun x e _ ↦ hh x e)).2
  refine ⟨_, ?_, h⟩
  have hcos : Integrable Real.cos normal := integrable_bound
    Real.continuous_cos.measurable.aemeasurable 1 (Eventually.of_forall Real.abs_cos_le_one)
  have hcos2 : Integrable (fun x ↦ Real.cos x ^ 2) normal := integrable_bound
    (Real.continuous_cos.pow 2).measurable.aemeasurable 1
    (Eventually.of_forall fun x ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact (sq_le_one_iff_abs_le_one _).mpr (Real.abs_cos_le_one _))
  have hcos2' : Integrable (fun x ↦ Real.cos (2 * x)) normal := integrable_bound
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable.aemeasurable 1
    (Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _)
  have hcov : (∫ x, Real.cos x ^ 2 ∂normal) = (1 + Real.exp (-2)) / 2 := by
    rw [show (fun x : ℝ ↦ Real.cos x ^ 2) = fun x ↦ (1 + Real.cos (2 * x)) / 2 from
      funext fun x ↦ by rw [Real.cos_two_mul]; ring]
    rw [integral_div, integral_add (integrable_const _) hcos2', integral_const,
      probReal_univ, one_smul]
    congr 1
    have htwo := (integral_gaussian_trig (v := 1) 2).1
    norm_num at htwo
    change 1 + (∫ x, Real.cos (2 * x) ∂gaussianReal 0 1) = _
    rw [htwo]
  have he : (∫ x, f' 0 x ∂normal) = (1 - Real.exp (-1)) ^ 2 / 4 := by
    simp only [f', perturbed, zero_mul, add_zero, shift]
    simp_rw [show ∀ x : ℝ, Real.cos x * ((Real.cos x - Real.exp (-1 / 2)) / 2) =
      (Real.cos x ^ 2 - Real.exp (-1 / 2) * Real.cos x) / 2 from fun _ ↦ by ring]
    rw [integral_div, integral_sub hcos2 (hcos.const_mul _), integral_const_mul,
      hcov, normal_mean_cos, ← Real.exp_add, show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num,
      show (-2 : ℝ) = -1 + -1 by norm_num, Real.exp_add]
    ring
  rw [he]
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact div_pos (sq_pos_of_pos (sub_pos.mpr hlt)) (by norm_num)


private theorem sineMean_not_quadratic (L : ℝ) :
    ¬ (∀ᶠ e in 𝓝[>] (0 : ℝ), |sineMean e| ≤ L * e ^ 2) := by
  intro hbound
  obtain ⟨d, hd, hderiv⟩ := sineMean_deriv
  have hdlim : Tendsto (fun e : ℝ ↦ sineMean e / e) (𝓝[>] 0) (𝓝 d) := by
    simpa only [zero_add, sineMean_zero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using hderiv.tendsto_slope_zero_right
  have hzero : Tendsto (fun e : ℝ ↦ L * e) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun e : ℝ ↦ L * e) := continuous_const.mul continuous_id
    have hc : ContinuousAt (fun e : ℝ ↦ L * e) (0 : ℝ) := hcont.continuousAt
    simpa only [mul_zero] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hle : d ≤ 0 := le_of_tendsto_of_tendsto hdlim hzero (by
    filter_upwards [eventually_mem_nhdsWithin, hbound] with e he hsmall
    have hep : 0 < e := he
    apply (div_le_iff₀ hep).2
    calc
      sineMean e ≤ |sineMean e| := le_abs_self _
      _ ≤ L * e ^ 2 := hsmall
      _ = (L * e) * e := by ring)
  exact (not_lt_of_ge hle) hd

universe u v

private theorem disproof_aux : ¬ (type_of% @OMA.S_mo_420813.main.{u, v}) := by
  rintro ⟨C, _, h⟩
  let K : ℝ := 1 + Real.exp (1 / 2)
  let L : ℝ := K * (C + 1) / 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbound (e : ℝ) (he : 0 < e) : |sineMean e| ≤ L * e ^ 2 := by
    let P : Measure (ULift.{u} ℝ) := normal.map ULift.up
    let N : ULift.{u} ℝ → ℝ := ULift.down
    let X : ULift.{u} ℝ → ℝ := perturbed e ∘ N
    have : IsProbabilityMeasure normal := by unfold normal; infer_instance
    have : IsProbabilityMeasure P := by unfold P; infer_instance
    have hN : HasLaw N normal P := by
      refine ⟨measurable_down.aemeasurable, ?_⟩
      change (normal.map (ULift.up : ℝ → ULift.{u} ℝ)).map ULift.down = normal
      rw [Measure.map_map measurable_down measurable_up]
      change Measure.map id normal = normal
      exact Measure.map_id
    have hX : MemLp X 2 P := by
      have hl : MemLp (perturbed e) 2 (P.map N) := hN.map_eq.symm ▸ perturbation_memLp e
      exact hl.comp_of_map hN.aemeasurable
    have hX0 : (∫ ω, X ω ∂P) = 0 :=
      (hN.integral_comp (perturbed_continuous e).aestronglyMeasurable).trans
        (perturbation_centered e)
    have hc : ∀ᵐ ω ∂P, |X ω - N ω| ≤ e := by
      refine Eventually.of_forall fun ω ↦ ?_
      change |N ω + e * shift (N ω) - N ω| ≤ e
      rw [add_sub_cancel_left, abs_mul, abs_of_pos he]
      exact mul_le_of_le_one_right he.le (shift_bound _)
    obtain ⟨Ω', m', Q, hQ, F, B, τ, hB, hτ, hfin, hτ2, hlaw, hvar⟩ :=
      h (ULift.{u} ℝ) P X N e he.le hX hX0 hN hc
    have : IsProbabilityMeasure Q := hQ
    have hsX : (∫ ω, Real.sin (X ω) ∂P) = sineMean e :=
      hN.integral_comp (Real.continuous_sin.comp (perturbed_continuous e)).aestronglyMeasurable
    have hsQ : (∫ ω, Real.sin (stoppedValue B τ ω) ∂Q) = sineMean e := by
      change (∫ ω, (Real.sin ∘ stoppedValue B τ) ω ∂Q) = _
      rw [hlaw.integral_comp Real.continuous_sin.aestronglyMeasurable,
        integral_map hX.aemeasurable Real.continuous_sin.aestronglyMeasurable, hsX]
    have hstop := mean_sine_bound hB hτ hfin hτ2 hlaw.aemeasurable (sq_pos_of_pos he)
    rw [hsQ] at hstop
    have hv : variance (duration τ) Q / e ^ 2 ≤ C * e ^ 2 := by
      apply (div_le_iff₀ (sq_pos_of_pos he)).2
      calc
        _ ≤ C * e ^ 4 := hvar
        _ = _ := by ring
    refine hstop.trans ?_
    change K * ((variance (duration τ) Q / e ^ 2 + e ^ 2) / 2) ≤ L * e ^ 2
    calc
      _ ≤ K * ((C * e ^ 2 + e ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (add_le_add_left hv _) (by norm_num)) hK
      _ = _ := by unfold L; ring
  apply sineMean_not_quadratic L
  filter_upwards [eventually_mem_nhdsWithin] with e he
  exact hbound e he

end OMA.S_mo_420813

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420813.main) :=
  OMA.S_mo_420813.disproof_aux
