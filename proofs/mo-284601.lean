import OMAStatements.S_mo_284601

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma hasLaw_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {μ : ℝ} {v : NNReal} (hZ : HasLaw Z (gaussianReal μ v) P)
    {p : ENNReal} (hp : p ≠ ⊤) : MemLp Z p P := by
  have hm : MemLp (id : ℝ → ℝ) p (P.map Z) := by
    rw [hZ.map_eq]
    exact memLp_id_gaussianReal' p hp
  exact (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).mp hm

private lemma hasLaw_integrable_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {μ : ℝ} {v : NNReal} (hZ : HasLaw Z (gaussianReal μ v) P) :
    Integrable (fun ω => Z ω ^ 4) P := by
  have h4 : MemLp Z 4 P := hasLaw_memLp hZ (by norm_num)
  have hpow := h4.integrable_norm_rpow (by norm_num) (by norm_num)
  refine hpow.congr (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Real.norm_eq_abs, show (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, (by decide : Even 4).pow_abs]

private lemma gaussian_std_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    (∫ ω, X ω ∂P = 0) ∧
    (∫ ω, X ω ^ 2 ∂P = 1) ∧
    (1 ≤ ∫ ω, X ω ^ 4 ∂P) := by
  have hX2 : MemLp X 2 P := hasLaw_memLp hX (by norm_num)
  have hint1 : ∫ ω, X ω ∂P = 0 := by
    rw [hX.integral_eq, integral_id_gaussianReal]
  have hint2 : ∫ ω, X ω ^ 2 ∂P = 1 := by
    have hve := variance_eq_sub (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := 1) 2 (by norm_num))
    rw [variance_id_gaussianReal] at hve
    simp only [id_eq, Pi.pow_apply, NNReal.coe_one] at hve
    rw [integral_id_gaussianReal] at hve
    have hid2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by linarith
    have heq : (fun ω => X ω ^ 2) = (fun x : ℝ => x ^ 2) ∘ X := rfl
    rw [heq, hX.integral_comp (by fun_prop), hid2]
  have hint4_int : Integrable (fun ω => X ω ^ 4) P := hasLaw_integrable_pow_four hX
  have hint2_int : Integrable (fun ω => X ω ^ 2) P := hX2.integrable_sq
  have hnonneg : 0 ≤ ∫ ω, (X ω ^ 2 - 1) ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  have hlin : ∫ ω, (X ω ^ 2 - 1) ^ 2 ∂P = ∫ ω, X ω ^ 4 ∂P - 2 * ∫ ω, X ω ^ 2 ∂P + 1 := by
    have heq : (fun ω => (X ω ^ 2 - 1) ^ 2) =
        fun ω => X ω ^ 4 - 2 * X ω ^ 2 + (1 : ℝ) := by
      ext ω
      ring
    have hi1 : Integrable (fun ω => X ω ^ 4 - 2 * X ω ^ 2) P :=
      hint4_int.sub (hint2_int.const_mul 2)
    rw [heq, integral_add hi1 (integrable_const 1),
      integral_sub hint4_int (hint2_int.const_mul 2), integral_const_mul, integral_const]
    simp
  rw [hlin, hint2] at hnonneg
  exact ⟨hint1, hint2, by linarith⟩

private lemma gaussian_pow_ne_ae_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    (k : ℕ) (hk : 1 ≤ k) : ¬ (fun ω => X ω ^ k) =ᵐ[P] 0 := by
  intro hzero
  have hX_zero : X =ᵐ[P] 0 := hzero.mono fun ω hω =>
    (pow_eq_zero_iff (by omega : k ≠ 0)).mp (by simpa using hω)
  have hsq_zero : (fun ω => X ω ^ 2) =ᵐ[P] 0 := hX_zero.mono fun ω hω => by simp [hω]
  have hint_zero : ∫ ω, X ω ^ 2 ∂P = 0 := by
    rw [integral_congr_ae hsq_zero]
    simp
  linarith [(gaussian_std_moments hX).2.1]

private lemma gaussian_zero_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z X : Ω → ℝ} {v : NNReal}
    (hZ : HasLaw Z (gaussianReal 0 v) P) (hX : HasLaw X (gaussianReal 0 1) P) :
    (∫ ω, Z ω ^ 2 ∂P = (v : ℝ)) ∧
    (∫ ω, Z ω ^ 4 ∂P = (v : ℝ) ^ 2 * ∫ ω, X ω ^ 4 ∂P) := by
  let c : ℝ := Real.sqrt (v : ℝ)
  have hc2 : (⟨c ^ 2, sq_nonneg c⟩ : NNReal) * 1 = v := by
    ext
    simp [c, Real.sq_sqrt (NNReal.coe_nonneg v)]
  have hZ' : HasLaw (fun ω => c * X ω) (gaussianReal 0 v) P := by
    have h := gaussianReal_const_mul hX c
    convert h using 2
    · simp
    · ext
      simp [c, Real.sq_sqrt (NNReal.coe_nonneg v)]
  have hsq_eq : ∫ ω, Z ω ^ 2 ∂P = ∫ ω, (c * X ω) ^ 2 ∂P := by
    have h1 : (fun ω => Z ω ^ 2) = (fun x : ℝ => x ^ 2) ∘ Z := rfl
    have h2 : (fun ω => (c * X ω) ^ 2) = (fun x : ℝ => x ^ 2) ∘ (fun ω => c * X ω) := rfl
    rw [h1, hZ.integral_comp (by fun_prop), h2, hZ'.integral_comp (by fun_prop)]
  have h2 : ∫ ω, Z ω ^ 2 ∂P = (v : ℝ) := by
    rw [hsq_eq]
    have hmul : (fun ω => (c * X ω) ^ 2) = fun ω => c ^ 2 * X ω ^ 2 := by
      ext ω
      ring
    rw [hmul, integral_const_mul, (gaussian_std_moments hX).2.1, mul_one]
    exact Real.sq_sqrt (NNReal.coe_nonneg v)
  have h4_eq : ∫ ω, Z ω ^ 4 ∂P = ∫ ω, (c * X ω) ^ 4 ∂P := by
    have h1 : (fun ω => Z ω ^ 4) = (fun x : ℝ => x ^ 4) ∘ Z := rfl
    have h2' : (fun ω => (c * X ω) ^ 4) = (fun x : ℝ => x ^ 4) ∘ (fun ω => c * X ω) := rfl
    rw [h1, hZ.integral_comp (by fun_prop), h2', hZ'.integral_comp (by fun_prop)]
  have h4 : ∫ ω, Z ω ^ 4 ∂P = (v : ℝ) ^ 2 * ∫ ω, X ω ^ 4 ∂P := by
    rw [h4_eq]
    have hmul : (fun ω => (c * X ω) ^ 4) = fun ω => c ^ 4 * X ω ^ 4 := by
      ext ω
      ring
    rw [hmul, integral_const_mul]
    congr 1
    calc c ^ 4 = (c ^ 2) ^ 2 := by ring
      _ = (v : ℝ) ^ 2 := by rw [Real.sq_sqrt (NNReal.coe_nonneg v)]
  exact ⟨h2, h4⟩

private lemma mo_284601_mp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (hY : AEMeasurable Y P)
    (hIndep : IndepFun X Y P) {μ : ℝ} {v : NNReal} (hv : 0 < v)
    (hη : HasLaw (fun ω => Y ω * X ω) (gaussianReal μ v) P)
    (hcov : covariance (fun ω => Y ω * X ω) X P = 0) :
    μ = 0 ∧
      P.map Y =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.sqrt (v : ℝ)) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (-Real.sqrt (v : ℝ)) := by
  let η : Ω → ℝ := fun ω => Y ω * X ω
  have hYX : IndepFun Y X P := hIndep.symm
  have hη4_mem : MemLp η 4 P := hasLaw_memLp hη (by norm_num)
  have hη2_mem : MemLp η 2 P := hη4_mem.mono_exponent (by norm_num)
  have hη1_int : Integrable η P := hη4_mem.integrable (by norm_num)
  have hη2_int : Integrable (fun ω => η ω ^ 2) P := hη2_mem.integrable_sq
  have hη4_int : Integrable (fun ω => η ω ^ 4) P := hasLaw_integrable_pow_four hη
  have hX4_mem : MemLp X 4 P := hasLaw_memLp hX (by norm_num)
  have hX2_mem : MemLp X 2 P := hX4_mem.mono_exponent (by norm_num)
  have hX1_int : Integrable X P := hX4_mem.integrable (by norm_num)
  have hX2_int : Integrable (fun ω => X ω ^ 2) P := hX2_mem.integrable_sq
  have hX4_int : Integrable (fun ω => X ω ^ 4) P := hasLaw_integrable_pow_four hX
  have hB : ∀ x y : ℝ, (1 : ℝ≥0∞) * ‖x‖ₑ * ‖y‖ₑ ≤ ‖x * y‖ₑ := by
    intro x y
    simp [enorm_mul]
  have hY1_int : Integrable Y P :=
    hYX.integrable_left_of_integrable_op (· * ·) 1 one_ne_zero hB hη1_int
      hY.aestronglyMeasurable hX.aemeasurable.aestronglyMeasurable
      (by simpa using gaussian_pow_ne_ae_zero hX 1 le_rfl)
  have hY2_int : Integrable (fun ω => Y ω ^ 2) P := by
    have hind2 : IndepFun (fun ω => Y ω ^ 2) (fun ω => X ω ^ 2) P :=
      hYX.comp (φ := (· ^ 2)) (ψ := (· ^ 2)) (by fun_prop) (by fun_prop)
    have hη2' : Integrable (fun ω => Y ω ^ 2 * X ω ^ 2) P := by
      refine hη2_int.congr (Filter.Eventually.of_forall fun ω => ?_)
      dsimp [η]
      ring
    exact hind2.integrable_left_of_integrable_op (· * ·) 1 one_ne_zero hB hη2'
      (hY.pow_const 2).aestronglyMeasurable (hX.aemeasurable.pow_const 2).aestronglyMeasurable
      (gaussian_pow_ne_ae_zero hX 2 (by norm_num))
  have hY4_int : Integrable (fun ω => Y ω ^ 4) P := by
    have hind4 : IndepFun (fun ω => Y ω ^ 4) (fun ω => X ω ^ 4) P :=
      hYX.comp (φ := (· ^ 4)) (ψ := (· ^ 4)) (by fun_prop) (by fun_prop)
    have hη4' : Integrable (fun ω => Y ω ^ 4 * X ω ^ 4) P := by
      refine hη4_int.congr (Filter.Eventually.of_forall fun ω => ?_)
      dsimp [η]
      ring
    exact hind4.integrable_left_of_integrable_op (· * ·) 1 one_ne_zero hB hη4'
      (hY.pow_const 4).aestronglyMeasurable (hX.aemeasurable.pow_const 4).aestronglyMeasurable
      (gaussian_pow_ne_ae_zero hX 4 (by norm_num))
  have hμ : μ = 0 := by
    have h1 : ∫ ω, η ω ∂P = μ := by
      rw [hη.integral_eq, integral_id_gaussianReal]
    have h2 : ∫ ω, η ω ∂P = (∫ ω, Y ω ∂P) * (∫ ω, X ω ∂P) :=
      hYX.integral_fun_mul_eq_mul_integral hY.aestronglyMeasurable hX.aemeasurable.aestronglyMeasurable
    rw [h2, (gaussian_std_moments hX).1, mul_zero] at h1
    exact h1.symm
  subst hμ
  have hη_moments := gaussian_zero_moments hη hX
  have hY2_eq : ∫ ω, Y ω ^ 2 ∂P = (v : ℝ) := by
    have hind2 : IndepFun (fun ω => Y ω ^ 2) (fun ω => X ω ^ 2) P :=
      hYX.comp (φ := (· ^ 2)) (ψ := (· ^ 2)) (by fun_prop) (by fun_prop)
    have hmul : ∫ ω, η ω ^ 2 ∂P = (∫ ω, Y ω ^ 2 ∂P) * (∫ ω, X ω ^ 2 ∂P) := by
      have heq : (fun ω => η ω ^ 2) = fun ω => Y ω ^ 2 * X ω ^ 2 := by
        ext ω
        dsimp [η]
        ring
      rw [heq]
      exact hind2.integral_fun_mul_eq_mul_integral
        (hY.pow_const 2).aestronglyMeasurable (hX.aemeasurable.pow_const 2).aestronglyMeasurable
    rw [hη_moments.1, (gaussian_std_moments hX).2.1, mul_one] at hmul
    exact hmul.symm
  have hY4_eq : ∫ ω, Y ω ^ 4 ∂P = (v : ℝ) ^ 2 := by
    have hind4 : IndepFun (fun ω => Y ω ^ 4) (fun ω => X ω ^ 4) P :=
      hYX.comp (φ := (· ^ 4)) (ψ := (· ^ 4)) (by fun_prop) (by fun_prop)
    have hmul : ∫ ω, η ω ^ 4 ∂P = (∫ ω, Y ω ^ 4 ∂P) * (∫ ω, X ω ^ 4 ∂P) := by
      have heq : (fun ω => η ω ^ 4) = fun ω => Y ω ^ 4 * X ω ^ 4 := by
        ext ω
        dsimp [η]
        ring
      rw [heq]
      exact hind4.integral_fun_mul_eq_mul_integral
        (hY.pow_const 4).aestronglyMeasurable (hX.aemeasurable.pow_const 4).aestronglyMeasurable
    rw [hη_moments.2] at hmul
    have hX4_pos : ∫ ω, X ω ^ 4 ∂P ≠ 0 := by linarith [(gaussian_std_moments hX).2.2]
    exact mul_right_cancel₀ hX4_pos hmul.symm
  have hY_sq_ae : (fun ω => (Y ω ^ 2 - (v : ℝ)) ^ 2) =ᵐ[P] 0 := by
    have hint_diff : ∫ ω, (Y ω ^ 2 - (v : ℝ)) ^ 2 ∂P = 0 := by
      have heq : (fun ω => (Y ω ^ 2 - (v : ℝ)) ^ 2) =
          fun ω => Y ω ^ 4 - 2 * (v : ℝ) * Y ω ^ 2 + (v : ℝ) ^ 2 := by
        ext ω
        ring
      have hi1 : Integrable (fun ω => Y ω ^ 4 - 2 * (v : ℝ) * Y ω ^ 2) P :=
        hY4_int.sub (by simpa only [mul_assoc] using hY2_int.const_mul (2 * (v : ℝ)))
      rw [heq, integral_add hi1 (integrable_const ((v : ℝ) ^ 2)),
        integral_sub hY4_int (by simpa only [mul_assoc] using hY2_int.const_mul (2 * (v : ℝ))),
        integral_const_mul, integral_const, hY4_eq, hY2_eq]
      simp
      ring
    refine (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      ?_).mp hint_diff
    have heq : (fun ω => (Y ω ^ 2 - (v : ℝ)) ^ 2) =
        fun ω => Y ω ^ 4 - 2 * (v : ℝ) * Y ω ^ 2 + (v : ℝ) ^ 2 := by
      ext ω
      ring
    rw [heq]
    exact (hY4_int.sub (hY2_int.const_mul _)).add (integrable_const _)
  have hY_sq_eq : ∀ᵐ ω ∂P, Y ω ^ 2 = (v : ℝ) :=
    hY_sq_ae.mono fun ω hω => sub_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hω))
  have hY1_eq : ∫ ω, Y ω ∂P = 0 := by
    have hcov_eq := covariance_eq_sub hη2_mem hX2_mem
    have hη_int0 : ∫ ω, η ω ∂P = 0 := by rw [hη.integral_eq, integral_id_gaussianReal]
    have hX_int0 : ∫ ω, X ω ∂P = 0 := (gaussian_std_moments hX).1
    have hind : IndepFun Y (fun ω => X ω ^ 2) P :=
      hYX.comp (φ := id) (ψ := (· ^ 2)) measurable_id (by fun_prop)
    have heq_mul : (η * X) = fun ω => Y ω * X ω ^ 2 := by
      ext ω
      dsimp [η]
      ring
    rw [hcov, hη_int0, hX_int0, zero_mul, sub_zero, heq_mul,
      hind.integral_fun_mul_eq_mul_integral hY.aestronglyMeasurable
        (hX.aemeasurable.pow_const 2).aestronglyMeasurable,
      (gaussian_std_moments hX).2.1, mul_one] at hcov_eq
    exact hcov_eq.symm
  let c : ℝ := Real.sqrt (v : ℝ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv)
  let Y' : Ω → ℝ := hY.mk Y
  have hY'_meas : Measurable Y' := hY.measurable_mk
  have hY_ae_Y' : Y =ᵐ[P] Y' := hY.ae_eq_mk
  let Sp : Set Ω := {ω | Y' ω = c}
  let Sn : Set Ω := {ω | Y' ω = -c}
  have hSp_meas : MeasurableSet Sp := hY'_meas (measurableSet_singleton c)
  have hSn_meas : MeasurableSet Sn := hY'_meas (measurableSet_singleton (-c))
  have hdisj : Disjoint Sp Sn := by
    rw [Set.disjoint_left]
    intro ω hp hn
    dsimp [Sp, Sn] at hp hn
    linarith [hp, hn]
  have hae_union : ∀ᵐ ω ∂P, ω ∈ Sp ∪ Sn := by
    refine (hY_sq_eq.and hY_ae_Y').mono fun ω ⟨hsq, heq⟩ => ?_
    have hsq' : Y' ω ^ 2 = c ^ 2 := by
      rw [← heq, hsq]
      exact (Real.sq_sqrt (NNReal.coe_nonneg v)).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hp | hn
    · exact Or.inl hp
    · exact Or.inr hn
  have hcompl_zero : P (Sp ∪ Sn)ᶜ = 0 := by rwa [ae_iff] at hae_union
  have hunion_one : P (Sp ∪ Sn) = 1 := by
    have hcomp := measure_compl (hSp_meas.union hSn_meas) (measure_ne_top P _)
    rw [hcompl_zero, measure_univ] at hcomp
    have hle : 1 ≤ P (Sp ∪ Sn) := tsub_eq_zero_iff_le.mp hcomp.symm
    exact le_antisymm prob_le_one hle
  have hsum_one : P Sp + P Sn = 1 := by
    rw [← measure_union hdisj hSn_meas, hunion_one]
  have hY_ind_ae : Y =ᵐ[P] fun ω => Sp.indicator (fun _ => c) ω + Sn.indicator (fun _ => -c) ω := by
    refine (hY_ae_Y'.and hae_union).mono fun ω ⟨heq, hun⟩ => ?_
    rw [heq]
    dsimp only
    rcases hun with hp | hn
    · have hnot : ω ∉ Sn := Set.disjoint_left.mp hdisj hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hnot, add_zero]
      exact hp
    · have hnot : ω ∉ Sp := Set.disjoint_right.mp hdisj hn
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hn, zero_add]
      exact hn
  have hY_ind_int : ∫ ω, Y ω ∂P = P.real Sp * c + P.real Sn * (-c) := by
    rw [integral_congr_ae hY_ind_ae,
      integral_add ((integrable_const c).indicator hSp_meas)
        ((integrable_const (-c)).indicator hSn_meas),
      integral_indicator hSp_meas, integral_indicator hSn_meas,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  rw [hY1_eq] at hY_ind_int
  have hreal_eq : P.real Sp = P.real Sn := by
    have hdiff : (P.real Sp - P.real Sn) * c = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hc_pos.ne')
  have hreal_sum : P.real Sp + P.real Sn = 1 := by
    rw [Measure.real_def, Measure.real_def,
      ← ENNReal.toReal_add (measure_ne_top P Sp) (measure_ne_top P Sn), hsum_one]
    simp
  have hp_real : P.real Sp = 1 / 2 := by linarith
  have hn_real : P.real Sn = 1 / 2 := by linarith
  have hp_enn : P Sp = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P Sp), ← Measure.real_def, hp_real, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hn_enn : P Sn = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P Sn), ← Measure.real_def, hn_real, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  refine ⟨rfl, ?_⟩
  rw [Measure.map_congr hY_ae_Y']
  ext s hs
  rw [Measure.map_apply hY'_meas hs, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul]
  by_cases hcs : Real.sqrt (v : ℝ) ∈ s <;> by_cases hncs : -Real.sqrt (v : ℝ) ∈ s
  · have hsub : (Y' ⁻¹' s : Set Ω) =ᵐ[P] (Sp ∪ Sn : Set Ω) := by
      filter_upwards [hae_union] with ω hun
      apply propext
      simp only [Set.mem_union] at hun
      change Y' ω ∈ s ↔ ω ∈ Sp ∨ ω ∈ Sn
      rcases hun with hp | hn
      · exact ⟨fun _ => Or.inl hp, fun _ => by
          have : Y' ω = Real.sqrt (v : ℝ) := hp
          rwa [this]⟩
      · exact ⟨fun _ => Or.inr hn, fun _ => by
          have : Y' ω = -Real.sqrt (v : ℝ) := hn
          rwa [this]⟩
    rw [measure_congr hsub, measure_union hdisj hSn_meas, hp_enn, hn_enn]
    simp [hcs, hncs]
  · have hsub : (Y' ⁻¹' s : Set Ω) =ᵐ[P] Sp := by
      filter_upwards [hae_union] with ω hun
      apply propext
      simp only [Set.mem_union] at hun
      change Y' ω ∈ s ↔ ω ∈ Sp
      rcases hun with hp | hn
      · exact ⟨fun _ => hp, fun _ => by
          have : Y' ω = Real.sqrt (v : ℝ) := hp
          rwa [this]⟩
      · exact ⟨fun h => False.elim (hncs (by
          have : Y' ω = -Real.sqrt (v : ℝ) := hn
          rwa [← this])),
          fun hp => False.elim (Set.disjoint_left.mp hdisj hp hn)⟩
    rw [measure_congr hsub, hp_enn]
    simp [hcs, hncs]
  · have hsub : (Y' ⁻¹' s : Set Ω) =ᵐ[P] Sn := by
      filter_upwards [hae_union] with ω hun
      apply propext
      simp only [Set.mem_union] at hun
      change Y' ω ∈ s ↔ ω ∈ Sn
      rcases hun with hp | hn
      · exact ⟨fun h => False.elim (hcs (by
          have : Y' ω = Real.sqrt (v : ℝ) := hp
          rwa [← this])),
          fun hn => False.elim (Set.disjoint_left.mp hdisj hp hn)⟩
      · exact ⟨fun _ => hn, fun _ => by
          have : Y' ω = -Real.sqrt (v : ℝ) := hn
          rwa [this]⟩
    rw [measure_congr hsub, hn_enn]
    simp [hcs, hncs]
  · have hsub : (Y' ⁻¹' s : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
      filter_upwards [hae_union] with ω hun
      apply propext
      simp only [Set.mem_union] at hun
      change Y' ω ∈ s ↔ False
      rcases hun with hp | hn
      · refine ⟨fun h => hcs ?_, False.elim⟩
        have : Y' ω = Real.sqrt (v : ℝ) := hp
        rwa [← this]
      · refine ⟨fun h => hncs ?_, False.elim⟩
        have : Y' ω = -Real.sqrt (v : ℝ) := hn
        rwa [← this]
    rw [measure_congr hsub, measure_empty]
    simp [hcs, hncs]

private lemma mo_284601_mpr
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (hY : AEMeasurable Y P)
    (hIndep : IndepFun X Y P) {v : NNReal}
    (hmap : P.map Y =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.sqrt (v : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-Real.sqrt (v : ℝ))) :
    HasLaw (fun ω => Y ω * X ω) (gaussianReal 0 v) P ∧
      covariance (fun ω => Y ω * X ω) X P = 0 := by
  let η : Ω → ℝ := fun ω => Y ω * X ω
  let c : ℝ := Real.sqrt (v : ℝ)
  have hc2 : (⟨c ^ 2, sq_nonneg c⟩ : NNReal) = v := by
    ext
    simp [c, Real.sq_sqrt (NNReal.coe_nonneg v)]
  have hη_law : HasLaw η (gaussianReal 0 v) P := by
    refine ⟨(hY.mul hX.aemeasurable), ?_⟩
    have hYX : IndepFun Y X P := hIndep.symm
    have hmap_Y_sf : SigmaFinite (P.map Y) := by
      rw [hmap]
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (Real.sqrt (v : ℝ)) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (-Real.sqrt (v : ℝ))) := ⟨by simp⟩
      infer_instance
    have hmap_X_sf : SigmaFinite (P.map X) := by
      rw [hX.map_eq]
      infer_instance
    change P.map (Y * X) = gaussianReal 0 v
    rw [hYX.map_mul_eq_map_mconv_map₀' (σf := hmap_Y_sf) (σg := hmap_X_sf) hY hX.aemeasurable,
      hmap, hX.map_eq, Measure.add_mconv, Measure.mconv_smul_left, Measure.mconv_smul_left,
      Measure.dirac_mconv, Measure.dirac_mconv]
    have h1 : Measure.map (fun y => c * y) (gaussianReal 0 1) = gaussianReal 0 v := by
      have h := (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) c).map_eq
      convert h using 2
      · rfl
      · simp
      · ext
        simp [c, Real.sq_sqrt (NNReal.coe_nonneg v)]
    have h2 : Measure.map (fun y => -c * y) (gaussianReal 0 1) = gaussianReal 0 v := by
      have h := (gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (-c)).map_eq
      convert h using 2
      · ext y
        simp [neg_mul]
      · simp
      · ext
        simp [c, Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [h1, h2, ← add_smul, ENNReal.add_halves, one_smul]
  refine ⟨hη_law, ?_⟩
  have hη2_mem : MemLp η 2 P := hasLaw_memLp hη_law (by norm_num)
  have hX2_mem : MemLp X 2 P := hasLaw_memLp hX (by norm_num)
  have hY_sq_int : Integrable (fun ω => Y ω ^ 2) P := by
    have hm : Integrable (fun x : ℝ => x ^ 2) (P.map Y) := by
      rw [hmap]
      exact ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by norm_num))
    exact (integrable_map_measure (by fun_prop) hY).mp hm
  have hY_mem2 : MemLp Y 2 P := memLp_two_iff_integrable_sq hY.aestronglyMeasurable |>.mpr hY_sq_int
  have hY1_int : Integrable Y P := hY_mem2.integrable (by norm_num)
  have hY_int0 : ∫ ω, Y ω ∂P = 0 := by
    change ∫ ω, id (Y ω) ∂P = 0
    rw [← integral_map hY aestronglyMeasurable_id, hmap,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
        ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp
  have hη_int0 : ∫ ω, η ω ∂P = 0 := by rw [hη_law.integral_eq, integral_id_gaussianReal]
  have hX_int0 : ∫ ω, X ω ∂P = 0 := (gaussian_std_moments hX).1
  rw [covariance_eq_sub hη2_mem hX2_mem, hη_int0, hX_int0, zero_mul, sub_zero]
  have heq : (η * X) = fun ω => Y ω * X ω ^ 2 := by
    ext ω
    dsimp [η]
    ring
  have hYX : IndepFun Y X P := hIndep.symm
  have hind : IndepFun Y (fun ω => X ω ^ 2) P :=
    hYX.comp (φ := id) (ψ := (· ^ 2)) measurable_id (by fun_prop)
  rw [heq, hind.integral_fun_mul_eq_mul_integral hY.aestronglyMeasurable
    (hX.aemeasurable.pow_const 2).aestronglyMeasurable, hY_int0, zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_284601.main := by
  intro Ω _ P _ X Y hX hY hIndep μ v hv
  constructor
  · rintro ⟨hη, hcov⟩
    exact mo_284601_mp hX hY hIndep hv hη hcov
  · rintro ⟨rfl, hmap⟩
    exact mo_284601_mpr hX hY hIndep hmap
