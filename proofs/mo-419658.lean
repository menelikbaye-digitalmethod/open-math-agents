import OMAStatements.S_mo_419658

open MeasureTheory AddCircle Filter Topology Complex
open scoped ENNReal

namespace OMA.P_mo_419658

open OMA.S_mo_419658

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
private instance : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩

private lemma coeffL1_eq (f : L1T) (k : ℤ) :
    coeffL1 f k = ∫ t : T1, fourier (-k) t * f t ∂haarT1 := by
  rfl

private lemma coeffL1_add (f g : L1T) (k : ℤ) :
    coeffL1 (f + g) k = coeffL1 f k + coeffL1 g k := by
  change fourierCoeff (T := (1 : ℝ)) (⇑(f + g)) k =
    fourierCoeff (T := (1 : ℝ)) (⇑f) k + fourierCoeff (T := (1 : ℝ)) (⇑g) k
  rw [fourierCoeff_congr_ae (Lp.coeFn_add f g)]
  exact congrFun (fourierCoeff.add (L1.integrable_coeFn f) (L1.integrable_coeFn g)) k

private lemma coeffL1_smul (c : ℂ) (f : L1T) (k : ℤ) :
    coeffL1 (c • f) k = c * coeffL1 f k := by
  change fourierCoeff (T := (1 : ℝ)) (⇑(c • f)) k = c * fourierCoeff (T := (1 : ℝ)) (⇑f) k
  rw [fourierCoeff_congr_ae (Lp.coeFn_smul c f)]
  exact fourierCoeff.const_smul (⇑f) c k

private lemma coeffL1_sub (f g : L1T) (k : ℤ) :
    coeffL1 (f - g) k = coeffL1 f k - coeffL1 g k := by
  rw [sub_eq_add_neg, coeffL1_add, ← neg_one_smul ℂ g, coeffL1_smul]
  ring

private lemma coeffL1_zero (k : ℤ) : coeffL1 0 k = 0 := by
  have := coeffL1_smul 0 (0 : L1T) k
  simpa using this

private lemma norm_fourier_apply (k : ℤ) (t : T1) : ‖@fourier (1 : ℝ) k t‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private lemma norm_coeffL1_le (f : L1T) (k : ℤ) : ‖coeffL1 f k‖ ≤ ‖f‖ := by
  rw [coeffL1_eq, L1.norm_eq_integral_norm]
  calc ‖∫ t : T1, fourier (-k) t * f t ∂haarT1‖
      ≤ ∫ t : T1, ‖fourier (-k) t * f t‖ ∂haarT1 := norm_integral_le_integral_norm _
    _ = ∫ t : T1, ‖f t‖ ∂haarT1 := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_mul, norm_fourier_apply, one_mul]

private noncomputable def coeffCLM (k : ℤ) : L1T →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => coeffL1 f k
      map_add' := fun f g => coeffL1_add f g k
      map_smul' := fun c f => by simpa using coeffL1_smul c f k }
    1 (fun f => by simpa using norm_coeffL1_le f k)

private lemma coeffL1_fourierL1 (m k : ℤ) :
    coeffL1 (fourierL1 m) k = if k = m then 1 else 0 := by
  change fourierCoeff (T := (1 : ℝ)) (⇑(@fourierLp (1 : ℝ) _ 1 _ m)) k = _
  rw [fourierCoeff_congr_ae (coeFn_fourierLp (T := (1 : ℝ)) 1 m),
    fourierCoeff_fourier (T := (1 : ℝ)) m, Pi.single_apply]

private lemma norm_conv_le (f g : L1T) : ‖conv f g‖ ≤ ‖f‖ * ‖g‖ := by
  have hf := L1.integrable_coeFn f
  have hg := L1.integrable_coeFn g
  have hconv_ae := MemLp.coeFn_toLp
    (memLp_one_iff_integrable.mpr (hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hg))
  change ‖(memLp_one_iff_integrable.mpr
    (hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hg)).toLp _‖ ≤ ‖f‖ * ‖g‖
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm f, L1.norm_eq_integral_norm g]
  have hnorm_eq : ∫ x : T1, ‖((memLp_one_iff_integrable.mpr
      (hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hg)).toLp _) x‖ ∂haarT1 =
      ∫ x : T1, ‖∫ y : T1, f y * g (x - y) ∂haarT1‖ ∂haarT1 := by
    refine integral_congr_ae ?_
    filter_upwards [hconv_ae] with x hx
    rw [hx, convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
  rw [hnorm_eq]
  have hint_prod : Integrable (fun p : T1 × T1 => ‖f p.2‖ * ‖g (p.1 - p.2)‖)
      (haarT1.prod haarT1) := by
    simpa [ContinuousLinearMap.mul_apply'] using
      (hf.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg.norm)
  have hle_pt : ∀ x : T1,
      ‖∫ y : T1, f y * g (x - y) ∂haarT1‖ ≤ ∫ y : T1, ‖f y‖ * ‖g (x - y)‖ ∂haarT1 := by
    intro x
    calc ‖∫ y : T1, f y * g (x - y) ∂haarT1‖
        ≤ ∫ y : T1, ‖f y * g (x - y)‖ ∂haarT1 := norm_integral_le_integral_norm _
      _ = ∫ y : T1, ‖f y‖ * ‖g (x - y)‖ ∂haarT1 := by
          simp_rw [norm_mul]
  have hint_lhs : Integrable (fun x : T1 => ‖∫ y : T1, f y * g (x - y) ∂haarT1‖) haarT1 := by
    have h1 := (hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hg).norm
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
  have hint_rhs : Integrable (fun x : T1 => ∫ y : T1, ‖f y‖ * ‖g (x - y)‖ ∂haarT1) haarT1 :=
    hint_prod.integral_prod_left
  calc ∫ x : T1, ‖∫ y : T1, f y * g (x - y) ∂haarT1‖ ∂haarT1
      ≤ ∫ x : T1, ∫ y : T1, ‖f y‖ * ‖g (x - y)‖ ∂haarT1 ∂haarT1 :=
        integral_mono hint_lhs hint_rhs hle_pt
    _ = ∫ y : T1, ∫ x : T1, ‖f y‖ * ‖g (x - y)‖ ∂haarT1 ∂haarT1 :=
        integral_integral_swap hint_prod
    _ = ∫ y : T1, ‖f y‖ * (∫ x : T1, ‖g x‖ ∂haarT1) ∂haarT1 := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖g x‖) y]
    _ = (∫ y : T1, ‖f y‖ ∂haarT1) * (∫ x : T1, ‖g x‖ ∂haarT1) := by
        rw [integral_mul_const]

private lemma coeffL1_conv (f g : L1T) (k : ℤ) :
    coeffL1 (conv f g) k = coeffL1 f k * coeffL1 g k := by
  have hf := L1.integrable_coeFn f
  have hg := L1.integrable_coeFn g
  have hconv_ae := MemLp.coeFn_toLp
    (memLp_one_iff_integrable.mpr (hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hg))
  have h1 : coeffL1 (conv f g) k =
      ∫ x : T1, ∫ y : T1, fourier (-k) x * (f y * g (x - y)) ∂haarT1 ∂haarT1 := by
    rw [coeffL1_eq]
    refine integral_congr_ae ?_
    filter_upwards [hconv_ae] with x hx
    rw [show (conv f g) x = convolution (⇑f) (⇑g) (ContinuousLinearMap.mul ℝ ℂ) haarT1 x from hx,
      convolution_def]
    simp only [ContinuousLinearMap.mul_apply', ← integral_const_mul]
  rw [h1]
  have hint_conv : Integrable (fun p : T1 × T1 => f p.2 * g (p.1 - p.2)) (haarT1.prod haarT1) := by
    simpa [ContinuousLinearMap.mul_apply'] using
      hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hg
  have hint_prod : Integrable (fun p : T1 × T1 => fourier (-k) p.1 * (f p.2 * g (p.1 - p.2)))
      (haarT1.prod haarT1) := by
    refine hint_conv.norm.mono' ?_ ?_
    · exact (((@fourier (1 : ℝ) (-k)).continuous.comp continuous_fst).aestronglyMeasurable).mul
        hint_conv.aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      rw [norm_mul, norm_fourier_apply, one_mul]
  rw [integral_integral_swap hint_prod]
  have hinner : ∀ y : T1,
      (∫ x : T1, fourier (-k) x * (f y * g (x - y)) ∂haarT1) =
        (fourier (-k) y * f y) * coeffL1 g k := by
    intro y
    rw [← integral_add_right_eq_self
      (fun x : T1 => fourier (-k) x * (f y * g (x - y))) y]
    have hrew : ∀ x : T1,
        fourier (-k) (x + y) * (f y * g (x + y - y)) =
          (fourier (-k) y * f y) * (fourier (-k) x * g x) := by
      intro x
      have hfadd : @fourier (1 : ℝ) (-k) (x + y) =
          @fourier (1 : ℝ) (-k) x * @fourier (1 : ℝ) (-k) y := by
        rw [fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add]
        rfl
      rw [add_sub_cancel_right, hfadd]
      ring
    simp_rw [hrew]
    rw [integral_const_mul, ← coeffL1_eq]
  simp_rw [hinner]
  rw [integral_mul_const, ← coeffL1_eq]

private noncomputable def diskRetract (z : ℂ) : ℂ :=
  z / ((max (1 : ℝ) ‖z‖ : ℝ) : ℂ)

private lemma continuous_diskRetract : Continuous diskRetract := by
  refine continuous_id.div ?_ (fun z => ?_)
  · exact Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
  · exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)).ne'

private lemma norm_diskRetract_le (z : ℂ) : ‖diskRetract z‖ ≤ 1 := by
  unfold diskRetract
  have hpos : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_one hpos]
  exact le_max_right 1 ‖z‖

private lemma diskRetract_eq_self {z : ℂ} (hz : ‖z‖ ≤ 1) : diskRetract z = z := by
  unfold diskRetract
  rw [max_eq_left hz]
  simp

private lemma integral_cont_mul_eq_zero (f : L1T) (hf : ∀ k : ℤ, coeffL1 f k = 0)
    (g : C(T1, ℂ)) : ∫ x : T1, g x * f x ∂haarT1 = 0 := by
  have hint_f : Integrable (⇑f) haarT1 := L1.integrable_coeFn f
  have hint_mul_cont : ∀ u : C(T1, ℂ), Integrable (fun x : T1 => u x * f x) haarT1 := fun u =>
    (hint_f.norm.const_mul ‖u‖).mono'
      (u.continuous.aestronglyMeasurable.mul hint_f.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm x) (norm_nonneg _))
  let Ψ : C(T1, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u => ∫ x : T1, u x * f x ∂haarT1
        map_add' := fun g1 g2 => by
          simpa [add_mul] using integral_add (hint_mul_cont g1) (hint_mul_cont g2)
        map_smul' := fun c u => by
          simpa [mul_assoc] using integral_const_mul c (fun x : T1 => u x * f x) }
      ‖f‖ (fun u => by
        rw [L1.norm_eq_integral_norm f]
        calc ‖∫ x : T1, u x * f x ∂haarT1‖
            ≤ ∫ x : T1, ‖u x * f x‖ ∂haarT1 := norm_integral_le_integral_norm _
          _ ≤ ∫ x : T1, ‖u‖ * ‖f x‖ ∂haarT1 := by
              refine integral_mono (hint_mul_cont u).norm (hint_f.norm.const_mul ‖u‖) fun x => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm x) (norm_nonneg _)
          _ = ‖u‖ * ∫ x : T1, ‖f x‖ ∂haarT1 := integral_const_mul _ _
          _ = (∫ x : T1, ‖f x‖ ∂haarT1) * ‖u‖ := mul_comm _ _)
  have hker : Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) ≤ LinearMap.ker Ψ.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change ∫ x : T1, fourier k x * f x ∂haarT1 = 0
    have hk := hf (-k)
    rw [coeffL1_eq, neg_neg] at hk
    exact hk
  have hker_top : LinearMap.ker Ψ.toLinearMap = ⊤ := by
    rw [eq_top_iff, ← span_fourier_closure_eq_top (T := (1 : ℝ))]
    exact Submodule.topologicalClosure_minimal _ hker
      (isClosed_eq Ψ.continuous (continuous_const (y := (0 : ℂ))))
  have hg : g ∈ LinearMap.ker Ψ.toLinearMap := by rw [hker_top]; trivial
  exact hg

private lemma exists_cont_seq_tendsto_ae (h : T1 → ℂ)
    (hh_meas : AEStronglyMeasurable h haarT1) (hh_norm : ∀ x : T1, ‖h x‖ ≤ 1) :
    ∃ p : ℕ → C(T1, ℂ), ∀ᵐ x ∂haarT1, Tendsto (fun m : ℕ => p m x) atTop (𝓝 (h x)) := by
  have hh_memLp : MemLp h 1 haarT1 := MemLp.of_bound hh_meas 1 (Eventually.of_forall hh_norm)
  let hLp : L1T := hh_memLp.toLp h
  have hdense := ContinuousMap.toLp_denseRange ℂ haarT1 ℂ (p := 1) ENNReal.one_ne_top
  have hex_seq : ∀ m : ℕ, ∃ p : C(T1, ℂ),
      ‖ContinuousMap.toLp 1 haarT1 ℂ p - hLp‖ < (1 / 2 : ℝ) ^ m := by
    intro m
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp (hdense hLp) _ hpos
    refine ⟨p, ?_⟩
    simpa [dist_eq_norm, norm_sub_rev] using hp
  choose p hp using hex_seq
  refine ⟨p, ?_⟩
  have hlint_le : ∀ m : ℕ, ∫⁻ x : T1, ‖p m x - h x‖ₑ ∂haarT1 ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
    intro m
    have hint_m : Integrable (fun x : T1 => p m x - h x) haarT1 :=
      ((p m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
        (memLp_one_iff_integrable.mp hh_memLp)
    have hnorm_eq : ∫ x : T1, ‖p m x - h x‖ ∂haarT1 =
        ‖ContinuousMap.toLp 1 haarT1 ℂ (p m) - hLp‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 1 haarT1 ℂ (p m)) hLp,
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) haarT1 (p m),
        MemLp.coeFn_toLp hh_memLp] with x hx1 hx2 hx3
      change ‖p m x - h x‖ = ‖((ContinuousMap.toLp 1 haarT1 ℂ (p m) - hLp : L1T) : T1 → ℂ) x‖
      rw [hx1, Pi.sub_apply, hx2, show (hLp : T1 → ℂ) x = h x from hx3]
    rw [← ofReal_integral_norm_eq_lintegral_enorm hint_m, hnorm_eq]
    exact ENNReal.ofReal_le_ofReal (hp m).le
  have hsum_ne_top : (∑' m : ℕ, ∫⁻ x : T1, ‖p m x - h x‖ₑ ∂haarT1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hlint_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hmeas_m : ∀ m : ℕ, AEMeasurable (fun x : T1 => ‖p m x - h x‖ₑ) haarT1 :=
    fun m => ((p m).continuous.aestronglyMeasurable.sub hh_meas).enorm
  have hlint_sum : (∫⁻ x : T1, ∑' m : ℕ, ‖p m x - h x‖ₑ ∂haarT1) ≠ ⊤ := by
    rw [lintegral_tsum hmeas_m]
    exact hsum_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_m) hlint_sum] with x hx
  have h0 : Tendsto (fun m : ℕ => ‖p m x - h x‖ₑ) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0' : Tendsto (fun m : ℕ => ENNReal.ofReal ‖p m x - h x‖) atTop (𝓝 (ENNReal.ofReal 0)) := by
    simpa [ofReal_norm] using h0
  have hreal : Tendsto (fun m : ℕ => (ENNReal.ofReal ‖p m x - h x‖).toReal) atTop
      (𝓝 (ENNReal.ofReal 0).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp h0'
  simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using hreal

private noncomputable def unitPhase (z : ℂ) : ℂ :=
  (starRingEnd ℂ) z / ((‖z‖ : ℝ) : ℂ)

private lemma measurable_unitPhase : Measurable unitPhase := by
  unfold unitPhase
  fun_prop

private lemma norm_unitPhase_le (z : ℂ) : ‖unitPhase z‖ ≤ 1 := by
  unfold unitPhase
  by_cases hz : z = 0
  · simp [hz]
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

private lemma unitPhase_mul (z : ℂ) : unitPhase z * z = ((‖z‖ : ℝ) : ℂ) := by
  unfold unitPhase
  by_cases hz : z = 0
  · simp [hz]
  · have hconj : (starRingEnd ℂ) z * z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    have hne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [div_mul_eq_mul_div, hconj, sq, mul_div_cancel_right₀ _ hne]

private lemma eq_zero_of_coeffL1_eq_zero (f : L1T) (hf : ∀ k : ℤ, coeffL1 f k = 0) : f = 0 := by
  have hint_f : Integrable (⇑f) haarT1 := L1.integrable_coeFn f
  have hcont_zero : ∀ g : C(T1, ℂ), ∫ x : T1, g x * f x ∂haarT1 = 0 :=
    integral_cont_mul_eq_zero f hf
  let h : T1 → ℂ := fun x => unitPhase (f x)
  have hh_meas : AEStronglyMeasurable h haarT1 :=
    (measurable_unitPhase.comp_aemeasurable hint_f.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  obtain ⟨p, hp_ae⟩ := exists_cont_seq_tendsto_ae h hh_meas (fun x => norm_unitPhase_le (f x))
  let g : ℕ → C(T1, ℂ) := fun j =>
    ⟨fun x => diskRetract (p j x), continuous_diskRetract.comp (p j).continuous⟩
  have hlim_int : Tendsto (fun j : ℕ => ∫ x : T1, g j x * f x ∂haarT1) atTop
      (𝓝 (∫ x : T1, h x * f x ∂haarT1)) := by
    refine tendsto_integral_of_dominated_convergence (fun x : T1 => ‖f x‖)
      (fun j => ((g j).continuous.aestronglyMeasurable).mul hint_f.aestronglyMeasurable)
      hint_f.norm (fun j => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul]
      calc ‖g j x‖ * ‖f x‖ ≤ 1 * ‖f x‖ :=
          mul_le_mul_of_nonneg_right (norm_diskRetract_le _) (norm_nonneg _)
        _ = ‖f x‖ := one_mul _
    · filter_upwards [hp_ae] with x hx
      have h1 : Tendsto (fun j : ℕ => g j x) atTop (𝓝 (h x)) := by
        rw [← diskRetract_eq_self (z := h x) (norm_unitPhase_le (f x))]
        exact (continuous_diskRetract.tendsto (h x)).comp hx
      exact h1.mul tendsto_const_nhds
  have hzero_seq : (fun j : ℕ => ∫ x : T1, g j x * f x ∂haarT1) = fun _ => 0 :=
    funext fun j => hcont_zero (g j)
  rw [hzero_seq] at hlim_int
  have hint_zero : (∫ x : T1, h x * f x ∂haarT1) = 0 :=
    tendsto_nhds_unique hlim_int tendsto_const_nhds
  have hh_mul : ∀ x : T1, h x * f x = ((‖f x‖ : ℝ) : ℂ) := fun x => unitPhase_mul (f x)
  simp_rw [hh_mul] at hint_zero
  have hre : (∫ x : T1, ((‖f x‖ : ℝ) : ℂ) ∂haarT1) = ((∫ x : T1, ‖f x‖ ∂haarT1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_f.norm
  rw [hre] at hint_zero
  have hnorm_zero : ‖f‖ = 0 := by
    rw [L1.norm_eq_integral_norm]
    exact Complex.ofReal_eq_zero.mp hint_zero
  exact norm_eq_zero.mp hnorm_zero

private lemma ext_of_coeffL1_eq {f g : L1T} (h : ∀ k : ℤ, coeffL1 f k = coeffL1 g k) : f = g := by
  apply sub_eq_zero.mp
  apply eq_zero_of_coeffL1_eq_zero
  intro k
  rw [coeffL1_sub, h k, sub_self]

private lemma conv_comm (f g : L1T) : conv f g = conv g f := by
  apply ext_of_coeffL1_eq
  intro k
  rw [coeffL1_conv, coeffL1_conv, mul_comm]

private lemma conv_assoc (f g h : L1T) : conv (conv f g) h = conv f (conv g h) := by
  apply ext_of_coeffL1_eq
  intro k
  rw [coeffL1_conv, coeffL1_conv, coeffL1_conv, coeffL1_conv, mul_assoc]

private lemma conv_fourierL1_left (m : ℤ) (g : L1T) :
    conv (fourierL1 m) g = coeffL1 g m • fourierL1 m := by
  apply ext_of_coeffL1_eq
  intro k
  rw [coeffL1_conv, coeffL1_smul, coeffL1_fourierL1]
  split_ifs with hkm
  · subst hkm; ring
  · ring

private lemma conv_fourierL1 (m n : ℤ) :
    conv (fourierL1 m) (fourierL1 n) = if m = n then fourierL1 n else 0 := by
  rw [conv_fourierL1_left, coeffL1_fourierL1]
  split_ifs with hmn
  · subst hmn; simp
  · simp

private lemma conv_add_left (f1 f2 g : L1T) : conv (f1 + f2) g = conv f1 g + conv f2 g := by
  apply ext_of_coeffL1_eq
  intro k
  rw [coeffL1_conv, coeffL1_add, coeffL1_add, coeffL1_conv, coeffL1_conv, add_mul]

private lemma conv_sub_left (f1 f2 g : L1T) : conv (f1 - f2) g = conv f1 g - conv f2 g := by
  apply ext_of_coeffL1_eq
  intro k
  rw [coeffL1_conv, coeffL1_sub, coeffL1_sub, coeffL1_conv, coeffL1_conv, sub_mul]

private lemma conv_smul_left (c : ℂ) (f g : L1T) : conv (c • f) g = c • conv f g := by
  apply ext_of_coeffL1_eq
  intro k
  rw [coeffL1_conv, coeffL1_smul, coeffL1_smul, coeffL1_conv, mul_assoc]

private lemma part1 (f g : L1T) :
    ‖conv f g‖ ≤ ‖f‖ * ‖g‖ ∧
    conv f g = conv g f ∧
    (∀ h : L1T, conv (conv f g) h = conv f (conv g h)) ∧
    (∀ k : ℤ, coeffL1 (conv f g) k = coeffL1 f k * coeffL1 g k) :=
  ⟨norm_conv_le f g, conv_comm f g, fun h => conv_assoc f g h, fun k => coeffL1_conv f g k⟩

private lemma part2 (n : ℕ) :
    closedIdealGen (polyP (n + 1)) =
      Submodule.span ℂ ({fourierL1 0, fourierL1 ((n + 1 : ℕ) : ℤ)} : Set L1T) := by
  let m : ℤ := ((n + 1 : ℕ) : ℤ)
  have hm0 : m ≠ 0 := by positivity
  let S : Submodule ℂ L1T := Submodule.span ℂ ({fourierL1 0, fourierL1 m} : Set L1T)
  have hS_fd : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  have hS_closed : IsClosed (S : Set L1T) := Submodule.closed_of_finiteDimensional S
  have hS_mul : ∀ f ∈ S, ∀ g : L1T, conv f g ∈ S := by
    intro f hf g
    rw [Submodule.mem_span_pair] at hf
    rcases hf with ⟨a, b, rfl⟩
    rw [conv_add_left, conv_smul_left, conv_smul_left, conv_fourierL1_left, conv_fourierL1_left]
    refine S.add_mem (S.smul_mem _ (S.smul_mem _ ?_)) (S.smul_mem _ (S.smul_mem _ ?_))
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let JS : ClosedConvIdeal := ⟨S, hS_closed, hS_mul⟩
  have hp_in_S : polyP (n + 1) ∈ S := by
    unfold polyP
    exact S.sub_mem (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Submodule.subset_span (Set.mem_insert _ _))
  apply le_antisymm
  · exact iInf₂_le JS hp_in_S
  · refine le_iInf₂ fun J hJ => ?_
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · have h0 : conv (polyP (n + 1)) (-fourierL1 0) = fourierL1 0 := by
        apply ext_of_coeffL1_eq
        intro k
        rw [coeffL1_conv, polyP, coeffL1_sub, ← neg_one_smul ℂ (fourierL1 0), coeffL1_smul,
          coeffL1_fourierL1, coeffL1_fourierL1]
        split_ifs with h1 h2
        · exfalso; exact hm0 (h1.symm.trans h2)
        · ring
        · ring
        · ring
      rw [← h0]
      exact J.mul_mem_right _ hJ _
    · have hm : conv (polyP (n + 1)) (fourierL1 m) = fourierL1 m := by
        apply ext_of_coeffL1_eq
        intro k
        rw [coeffL1_conv, polyP, coeffL1_sub, coeffL1_fourierL1, coeffL1_fourierL1]
        split_ifs with h1 h2
        · exfalso; exact hm0 (h1.symm.trans h2)
        · ring
        · ring
        · ring
      rw [← hm]
      exact J.mul_mem_right _ hJ _

private lemma part3 : I_submod = Submodule.span ℂ ({fourierL1 0} : Set L1T) := by
  apply le_antisymm
  · intro f hf
    have hf1 : f ∈ closedIdealGen (polyP 1) := iInf_le (fun n : ℕ => closedIdealGen (polyP (n + 1))) 0 hf
    have hf2 : f ∈ closedIdealGen (polyP 2) := iInf_le (fun n : ℕ => closedIdealGen (polyP (n + 1))) 1 hf
    rw [part2 0] at hf1
    rw [part2 1] at hf2
    rw [Submodule.mem_span_pair] at hf1 hf2
    rcases hf1 with ⟨a, b, rfl⟩
    rcases hf2 with ⟨c, d, heq⟩
    have hcoeff := congrArg (fun g => coeffL1 g 1) heq
    simp only [coeffL1_add, coeffL1_smul, coeffL1_fourierL1] at hcoeff
    have hb0 : b = 0 := by
      norm_num at hcoeff
      exact hcoeff.symm
    rw [hb0, zero_smul, add_zero]
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _))
  · refine le_iInf fun n => ?_
    rw [part2 n]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

private lemma quotientCharacter_ext {χ₁ χ₂ : QuotientCharacter} (h : χ₁.toFun = χ₂.toFun) :
    χ₁ = χ₂ := by
  cases χ₁
  cases χ₂
  congr

private noncomputable def charOfInt (k : {k : ℤ // k ≠ 0}) : QuotientCharacter := by
  let φ : L1T →L[ℂ] ℂ := coeffCLM k.1
  have hker : I_submod ≤ LinearMap.ker φ.toLinearMap := by
    rw [part3, Submodule.span_le]
    rintro _ rfl
    change coeffL1 (fourierL1 0) k.1 = 0
    rw [coeffL1_fourierL1]
    simp [k.2]
  let ψ_lin : (L1T ⧸ I_submod) →ₗ[ℂ] ℂ := I_submod.liftQ φ.toLinearMap hker
  have hcont : Continuous ψ_lin := by
    rw [(Submodule.isQuotientMap_mkQ I_submod).continuous_iff]
    exact φ.continuous
  let ψ : (L1T ⧸ I_submod) →L[ℂ] ℂ := ⟨ψ_lin, hcont⟩
  have hnonzero : ψ ≠ 0 := by
    intro h0
    have h1 : ψ (Submodule.Quotient.mk (fourierL1 k.1)) = 0 := by rw [h0]; rfl
    have h2 : ψ (Submodule.Quotient.mk (fourierL1 k.1)) = 1 := by
      change coeffL1 (fourierL1 k.1) k.1 = 1
      rw [coeffL1_fourierL1]
      simp
    exact one_ne_zero (h2.symm.trans h1)
  have hmul : ∀ f g : L1T,
      ψ (Submodule.Quotient.mk (conv f g)) =
        ψ (Submodule.Quotient.mk f) * ψ (Submodule.Quotient.mk g) := by
    intro f g
    change coeffL1 (conv f g) k.1 = coeffL1 f k.1 * coeffL1 g k.1
    exact coeffL1_conv f g k.1
  exact ⟨ψ, hnonzero, hmul⟩

private lemma charOfInt_apply (k : {k : ℤ // k ≠ 0}) (f : L1T) :
    (charOfInt k).toFun (Submodule.Quotient.mk f) = coeffL1 f k.1 := rfl

private lemma part4 :
    ∃ e : QuotientCharacter ≃ {k : ℤ // k ≠ 0},
      ∀ (χ : QuotientCharacter) (f : L1T),
        χ.toFun (Submodule.Quotient.mk f) = coeffL1 f (e χ).1 := by
  have hbij : Function.Bijective charOfInt := by
    constructor
    · intro k1 k2 h
      have heval := congrArg (fun χ : QuotientCharacter =>
        χ.toFun (Submodule.Quotient.mk (fourierL1 k1.1))) h
      rw [charOfInt_apply, charOfInt_apply, coeffL1_fourierL1, coeffL1_fourierL1] at heval
      simp only [ite_true] at heval
      ext
      by_contra hne
      simp [Ne.symm hne] at heval
    · intro χ
      let φ : L1T →L[ℂ] ℂ :=
        ⟨χ.toFun.toLinearMap.comp I_submod.mkQ,
          χ.toFun.continuous.comp (Submodule.isQuotientMap_mkQ I_submod).continuous⟩
      have hφ_apply : ∀ f : L1T, φ f = χ.toFun (Submodule.Quotient.mk f) := fun _ => rfl
      have hφ_mul : ∀ f g : L1T, φ (conv f g) = φ f * φ g := fun f g => χ.map_conv f g
      have hidem : ∀ m : ℤ, φ (fourierL1 m) = 0 ∨ φ (fourierL1 m) = 1 := by
        intro m
        have hsq : φ (fourierL1 m) = φ (fourierL1 m) * φ (fourierL1 m) := by
          rw [← hφ_mul, conv_fourierL1, if_pos rfl]
        have hfac : φ (fourierL1 m) * (φ (fourierL1 m) - 1) = 0 := by linear_combination -hsq
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      have hex : ∃ k : ℤ, φ (fourierL1 k) = 1 := by
        by_contra hall
        push Not at hall
        have hall0 : ∀ m : ℤ, φ (fourierL1 m) = 0 := fun m => (hidem m).resolve_right (hall m)
        have hker : Submodule.span ℂ (Set.range (@fourierLp (1 : ℝ) _ 1 _)) ≤
            LinearMap.ker φ.toLinearMap := by
          rw [Submodule.span_le]
          rintro _ ⟨m, rfl⟩
          exact hall0 m
        have hker_top : LinearMap.ker φ.toLinearMap = ⊤ := by
          rw [eq_top_iff, ← span_fourierLp_closure_eq_top (T := (1 : ℝ)) (p := 1) ENNReal.one_ne_top]
          exact Submodule.topologicalClosure_minimal _ hker
            (isClosed_eq φ.continuous (continuous_const (y := (0 : ℂ))))
        apply χ.nonzero
        ext q
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective I_submod q
        have hf : f ∈ LinearMap.ker φ.toLinearMap := by rw [hker_top]; trivial
        exact hf
      obtain ⟨k, hk⟩ := hex
      have hk0 : k ≠ 0 := by
        intro h0
        subst h0
        have hmem : fourierL1 0 ∈ I_submod := by
          rw [part3]
          exact Submodule.subset_span (Set.mem_singleton _)
        have hz : φ (fourierL1 0) = 0 := by
          rw [hφ_apply, (Submodule.Quotient.mk_eq_zero I_submod).mpr hmem, map_zero]
        exact one_ne_zero (hk.symm.trans hz)
      have huniq : ∀ m : ℤ, φ (fourierL1 m) = coeffL1 (fourierL1 m) k := by
        intro m
        rw [coeffL1_fourierL1]
        split_ifs with hkm
        · subst hkm; exact hk
        · have h0 : φ (fourierL1 k) * φ (fourierL1 m) = 0 := by
            rw [← hφ_mul, conv_fourierL1, if_neg hkm, map_zero]
          rw [hk, one_mul] at h0
          exact h0
      have hdiff_ker : Submodule.span ℂ (Set.range (@fourierLp (1 : ℝ) _ 1 _)) ≤
          LinearMap.ker (φ - coeffCLM k).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        change φ (fourierL1 m) - coeffL1 (fourierL1 m) k = 0
        exact sub_eq_zero.mpr (huniq m)
      have hdiff_top : LinearMap.ker (φ - coeffCLM k).toLinearMap = ⊤ := by
        rw [eq_top_iff, ← span_fourierLp_closure_eq_top (T := (1 : ℝ)) (p := 1) ENNReal.one_ne_top]
        exact Submodule.topologicalClosure_minimal _ hdiff_ker
          (isClosed_eq (φ - coeffCLM k).continuous (continuous_const (y := (0 : ℂ))))
      refine ⟨⟨k, hk0⟩, ?_⟩
      apply quotientCharacter_ext
      ext q
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective I_submod q
      have hf : f ∈ LinearMap.ker (φ - coeffCLM k).toLinearMap := by rw [hdiff_top]; trivial
      exact (sub_eq_zero.mp hf).symm
  let e : QuotientCharacter ≃ {k : ℤ // k ≠ 0} := (Equiv.ofBijective charOfInt hbij).symm
  refine ⟨e, fun χ f => ?_⟩
  have heq : charOfInt (e χ) = χ := (Equiv.ofBijective charOfInt hbij).apply_symm_apply χ
  conv_lhs => rw [← heq]
  exact charOfInt_apply (e χ) f

end OMA.P_mo_419658

theorem OMA.solution : type_of% @OMA.S_mo_419658.main :=
  ⟨OMA.P_mo_419658.part1, OMA.P_mo_419658.part2, OMA.P_mo_419658.part3, OMA.P_mo_419658.part4⟩
