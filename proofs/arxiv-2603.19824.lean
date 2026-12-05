import OMAStatements.S_arxiv_2603_19824

namespace OMAProof_arxiv_2603_19824

open MeasureTheory Set Filter Topology
open scoped ENNReal

open OMA.S_arxiv_2603_19824

abbrev I01 : Set ℝ := Set.Icc 0 1

/-! ### Section 1: `unitMeasure` and `L^p` / Hölder helpers -/

lemma unitMeasure_univ : unitMeasure Set.univ = 1 := by
  simp [unitMeasure, Real.volume_Icc]

instance unitMeasure_isProbability : IsProbabilityMeasure unitMeasure :=
  ⟨unitMeasure_univ⟩

lemma memLp_integrableOn {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hf : MemLp f p unitMeasure) : IntegrableOn f I01 volume := by
  exact memLp_one_iff_integrable.mp (hf.mono_exponent hp)

lemma integrableOn_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IntegrableOn f I01 volume)
    {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01) :
    IntervalIntegrable f volume a b := by
  refine (hf.mono_set ?_).intervalIntegrable
  exact uIcc_subset_Icc ha hb

lemma integrableOn_mul_continuousOn {f g : ℝ → ℝ}
    (hf : IntegrableOn f I01 volume) (hg : ContinuousOn g I01) :
    IntegrableOn (fun t => f t * g t) I01 volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hmeas : AEStronglyMeasurable g unitMeasure :=
    hg.aestronglyMeasurable measurableSet_Icc
  have hb : ∀ᵐ t ∂unitMeasure, ‖g t‖ ≤ C := by
    dsimp only [unitMeasure]
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun t ht => hC t ht
  have hmul : Integrable (fun t => g t * f t) unitMeasure :=
    hf.bdd_mul hmeas hb
  simpa [IntegrableOn, unitMeasure, mul_comm] using hmul

lemma exists_continuous_L1_approx {f : ℝ → ℝ}
    (hf : IntegrableOn f I01 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∫ t in I01, |f t - g t| ≤ ε := by
  let f0 : ℝ → ℝ := I01.indicator f
  have hf0_int : Integrable f0 volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf
  have hf0_mem : MemLp f0 1 volume := memLp_one_iff_integrable.mpr hf0_int
  have hε0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨g, _, hg_le, hg_cont, hg_mem⟩ :=
    hf0_mem.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top hε0
  refine ⟨g, hg_cont, ?_⟩
  have hsub_int : Integrable (fun t => f0 t - g t) volume :=
    hf0_int.sub (memLp_one_iff_integrable.mp hg_mem)
  have hle1 : ∫ t in I01, |f t - g t| ≤ ∫ t, |f0 t - g t| := by
    have h1 : ∫ t in I01, |f t - g t| = ∫ t in I01, |f0 t - g t| := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      simp [f0, ht]
    rw [h1]
    exact setIntegral_le_integral hsub_int.abs (ae_of_all _ fun t => abs_nonneg _)
  have hle2 : ∫ t, |f0 t - g t| = (eLpNorm (f0 - g) 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have hsub_eq : (fun x => ‖(f0 - g) x‖ₑ) = (fun x => ‖f0 x - g x‖ₑ) := rfl
    rw [hsub_eq, ← integral_norm_eq_lintegral_enorm hsub_int.aestronglyMeasurable]
    simp [Real.norm_eq_abs]
  have hle3 : (eLpNorm (f0 - g) 1 volume).toReal ≤ ε := by
    calc (eLpNorm (f0 - g) 1 volume).toReal
        ≤ (ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_le
      _ = ε := ENNReal.toReal_ofReal hε.le
  linarith

noncomputable def holderExp (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 1 else 1 - 1 / p.toReal

lemma holderExp_pos {p : ℝ≥0∞} (hp : 1 < p) : 0 < holderExp p := by
  unfold holderExp
  split_ifs with htop
  · norm_num
  · have hp1 : (1 : ℝ) < p.toReal := by
      have h1 : (1 : ℝ≥0∞).toReal < p.toReal :=
        ENNReal.toReal_strict_mono htop hp
      simpa using h1
    have hdiv : 1 / p.toReal < 1 := by
      rw [div_lt_one (by linarith)]
      exact hp1
    linarith

lemma holderExp_le_one {p : ℝ≥0∞} (hp : 1 < p) : holderExp p ≤ 1 := by
  unfold holderExp
  split_ifs with htop
  · exact le_rfl
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (ne_of_gt (lt_trans zero_lt_one hp)) htop
    have : 0 ≤ 1 / p.toReal := by positivity
    linarith

lemma setIntegral_abs_le_eLpNorm {p : ℝ≥0∞} (hp : 1 < p) {f : ℝ → ℝ}
    (hf : MemLp f p unitMeasure) {s : Set ℝ}
    (hs_meas : MeasurableSet s) (hs_sub : s ⊆ I01) :
    ∫ t in s, |f t| ≤ (eLpNorm f p unitMeasure).toReal * (volume s).toReal ^ holderExp p := by
  have hf_int_s : IntegrableOn f s volume :=
    (memLp_integrableOn hp.le hf).mono_set hs_sub
  have hvol_le : volume s ≤ 1 := by
    calc volume s ≤ volume I01 := measure_mono hs_sub
      _ = 1 := by simp [I01, Real.volume_Icc]
  have hvol_ne_top : volume s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hvol_le
  have hL1 : ENNReal.ofReal (∫ t in s, |f t|) = eLpNorm f 1 (volume.restrict s) := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    rw [← ofReal_integral_norm_eq_lintegral_enorm hf_int_s]
    simp [Real.norm_eq_abs]
  have hmono_meas : volume.restrict s ≤ unitMeasure :=
    Measure.restrict_mono hs_sub le_rfl
  by_cases htop : p = ⊤
  · subst htop
    simp only [holderExp, ↓reduceIte, Real.rpow_one]
    have hle : eLpNorm f 1 (volume.restrict s) ≤
        eLpNorm f ⊤ (volume.restrict s) * (volume.restrict s Set.univ) ^ (1 / (1 : ℝ)) := by
      have := eLpNorm'_le_eLpNormEssSup_mul_rpow_measure_univ (f := f) (μ := volume.restrict s)
        (q := 1) zero_lt_one
      simpa [eLpNorm_one_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm, eLpNorm_exponent_top]
        using this
    have hle2 : eLpNorm f 1 (volume.restrict s) ≤
        eLpNorm f ⊤ unitMeasure * volume s := by
      refine hle.trans ?_
      rw [Measure.restrict_apply_univ, div_one, ENNReal.rpow_one]
      gcongr
    have hne : eLpNorm f ⊤ unitMeasure * volume s ≠ ⊤ :=
      ENNReal.mul_ne_top hf.eLpNorm_ne_top hvol_ne_top
    have htr := ENNReal.toReal_mono hne (hL1 ▸ hle2)
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg hs_meas fun _ _ => abs_nonneg _),
      ENNReal.toReal_mul] at htr
    exact htr
  · have hp_real_gt : (1 : ℝ) < p.toReal := by
      have := ENNReal.toReal_strict_mono htop hp
      simpa using this
    have hp_pos : (0 : ℝ) < p.toReal := by linarith
    have hp_ne0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
    have h1_le : (1 : ℝ) ≤ p.toReal := hp_real_gt.le
    have hle : eLpNorm' f 1 (volume.restrict s) ≤
        eLpNorm' f p.toReal (volume.restrict s) *
          (volume.restrict s Set.univ) ^ (1 / (1 : ℝ) - 1 / p.toReal) :=
      eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ zero_lt_one h1_le
        (hf.aestronglyMeasurable.mono_measure hmono_meas)
    have hle2 : eLpNorm f 1 (volume.restrict s) ≤
        eLpNorm f p unitMeasure * (volume s) ^ (1 - 1 / p.toReal) := by
      rw [eLpNorm_eq_eLpNorm' one_ne_zero ENNReal.one_ne_top]
      rw [eLpNorm_eq_eLpNorm' hp_ne0 htop]
      simp only [ENNReal.toReal_one]
      refine hle.trans ?_
      rw [Measure.restrict_apply_univ, div_one]
      gcongr
    have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
      have : 1 / p.toReal ≤ 1 := by rw [div_le_one hp_pos]; exact h1_le
      linarith
    have hrpow_ne_top : (volume s) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hexp_nn hvol_ne_top
    have hne : eLpNorm f p unitMeasure * (volume s) ^ (1 - 1 / p.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top hf.eLpNorm_ne_top hrpow_ne_top
    have htr := ENNReal.toReal_mono hne (hL1 ▸ hle2)
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg hs_meas fun _ _ => abs_nonneg _),
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htr
    simpa [holderExp, htop] using htr

lemma intervalIntegral_abs_le_eLpNorm {p : ℝ≥0∞} (hp : 1 < p) {f : ℝ → ℝ}
    (hf : MemLp f p unitMeasure) {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01)
    (hab : a ≤ b) :
    ∫ t in a..b, |f t| ≤ (eLpNorm f p unitMeasure).toReal * (b - a) ^ holderExp p := by
  rw [intervalIntegral.integral_of_le hab]
  have hsub : Set.Ioc a b ⊆ I01 := fun t ht => ⟨le_trans ha.1 ht.1.le, le_trans ht.2 hb.2⟩
  have h := setIntegral_abs_le_eLpNorm hp hf measurableSet_Ioc hsub
  simpa [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using h

/-! ### Section 2: Generic Subinterval Banach Fixed Point & Stability for Volterra IVP -/

lemma exists_step_partition {L : ℝ → ℝ}
    (hL_int : IntegrableOn L I01 volume)
    (hL_nn : ∀ t ∈ I01, 0 ≤ L t) :
    ∃ M : ℕ, 0 < M ∧ ∀ k < M,
      ∫ t in ((k : ℝ) / M)..(((k + 1 : ℕ) : ℝ) / M), L t ≤ 1 / 2 := by
  let A : ℝ → ℝ := fun x => ∫ t in 0..x, L t
  have hA_cont : ContinuousOn A I01 := by
    have h := intervalIntegral.continuousOn_primitive_interval (f := L) (μ := volume) (a := 0) (b := 1)
      (by simpa [I01, Set.uIcc_of_le (zero_le_one' ℝ)] using hL_int)
    simpa [I01, Set.uIcc_of_le (zero_le_one' ℝ)] using h
  have hA_unif : UniformContinuousOn A I01 :=
    isCompact_Icc.uniformContinuousOn_of_continuous hA_cont
  rw [Metric.uniformContinuousOn_iff] at hA_unif
  obtain ⟨δ, hδ_pos, hδ⟩ := hA_unif (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N + 1, Nat.succ_pos N, fun k hk => ?_⟩
  set M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have ha : (k : ℝ) / M ∈ I01 :=
    ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hk.le)⟩
  have hb : ((k + 1 : ℕ) : ℝ) / M ∈ I01 :=
    ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hk)⟩
  have hab : (k : ℝ) / M ≤ ((k + 1 : ℕ) : ℝ) / M := by
    apply div_le_div_of_nonneg_right _ hM_pos.le
    exact_mod_cast Nat.le_succ k
  have hdist : dist (((k + 1 : ℕ) : ℝ) / M) ((k : ℝ) / M) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
    have hsub : ((k + 1 : ℕ) : ℝ) / M - (k : ℝ) / M = 1 / M := by
      push_cast; ring
    rw [hsub]
    have hM_gt : 1 / δ < (M : ℝ) := by
      have : (N : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self N
      linarith
    rwa [div_lt_iff₀ hM_pos, ← div_lt_iff₀' hδ_pos]
  have hAdist := hδ _ hb _ ha hdist
  have hdiff : ∫ t in ((k : ℝ) / M)..(((k + 1 : ℕ) : ℝ) / M), L t =
      A (((k + 1 : ℕ) : ℝ) / M) - A ((k : ℝ) / M) := by
    dsimp only [A]
    have h0a := integrableOn_intervalIntegrable hL_int ⟨le_rfl, zero_le_one⟩ ha
    have hab_int := integrableOn_intervalIntegrable hL_int ha hb
    linarith [intervalIntegral.integral_add_adjacent_intervals h0a hab_int]
  rw [hdiff]
  have hnn : 0 ≤ A (((k + 1 : ℕ) : ℝ) / M) - A ((k : ℝ) / M) := by
    rw [← hdiff]
    exact intervalIntegral.integral_nonneg hab fun t ht =>
      hL_nn t ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩
  rw [Real.dist_eq, abs_of_nonneg hnn] at hAdist
  exact hAdist.le

/-- Existence of a continuous Volterra solution on a small step `[a, b]` with `∫_a^b L ≤ 1/2`. -/
lemma volterra_step_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → E} {L : ℝ → ℝ}
    (hF_int : ∀ u : ℝ → E, ContinuousOn u I01 →
      IntegrableOn (fun t => F t (u t)) I01 volume)
    (hL_int : IntegrableOn L I01 volume)
    (hL_nn : ∀ t ∈ I01, 0 ≤ L t)
    (hF_lip : ∀ t ∈ I01, ∀ u v : E, ‖F t u - F t v‖ ≤ L t * ‖u - v‖)
    {a b : ℝ} (ha : a ∈ I01) (hb : b ∈ I01) (hab : a ≤ b)
    (hstep : ∫ t in a..b, L t ≤ 1 / 2) (y_a : E) :
    ∃ u : ℝ → E, Continuous u ∧
      ∀ x ∈ Set.Icc a b, u x = y_a + ∫ t in a..x, F t (u t) := by
  let ext : (BoundedContinuousFunction (Set.Icc a b) E) → (ℝ → E) :=
    fun u t => u (Set.projIcc a b hab t)
  have hext_cont : ∀ u, Continuous (ext u) := fun u =>
    u.continuous.comp continuous_projIcc
  have hext_int : ∀ u, IntegrableOn (fun t => F t (ext u t)) I01 volume :=
    fun u => hF_int (ext u) (hext_cont u).continuousOn
  have hIcc_sub : Set.Icc a b ⊆ I01 :=
    fun t ht => ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩
  let Tfun : (BoundedContinuousFunction (Set.Icc a b) E) → (Set.Icc a b) → E :=
    fun u x => y_a + ∫ t in a..x.1, F t (ext u t)
  have hT_cont : ∀ u, Continuous (Tfun u) := by
    intro u
    have hcontOn : ContinuousOn (fun x => y_a + ∫ t in a..x, F t (ext u t)) (Set.Icc a b) := by
      refine continuousOn_const.add ?_
      have hi : IntegrableOn (fun t => F t (ext u t)) (Set.uIcc a b) volume :=
        (hext_int u).mono_set (uIcc_subset_Icc ha hb)
      have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) hi
      rwa [Set.uIcc_of_le hab] at hc
    exact continuousOn_iff_continuous_domRestrict.mp hcontOn
  let T : BoundedContinuousFunction (Set.Icc a b) E → BoundedContinuousFunction (Set.Icc a b) E :=
    fun u => BoundedContinuousFunction.mkOfCompact ⟨Tfun u, hT_cont u⟩
  have hT_contr : ContractingWith (1 / 2 : NNReal) T := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro x
    change dist (y_a + ∫ t in a..x.1, F t (ext u t)) (y_a + ∫ t in a..x.1, F t (ext v t)) ≤ _
    rw [dist_add_left, dist_eq_norm]
    have hx_unit : x.1 ∈ I01 := hIcc_sub x.2
    have hiu : IntervalIntegrable (fun t => F t (ext u t)) volume a x.1 :=
      integrableOn_intervalIntegrable (hext_int u) ha hx_unit
    have hiv : IntervalIntegrable (fun t => F t (ext v t)) volume a x.1 :=
      integrableOn_intervalIntegrable (hext_int v) ha hx_unit
    rw [← intervalIntegral.integral_sub hiu hiv]
    have h1 : ‖∫ t in a..x.1, (F t (ext u t) - F t (ext v t))‖ ≤
        ∫ t in a..x.1, ‖F t (ext u t) - F t (ext v t)‖ :=
      intervalIntegral.norm_integral_le_integral_norm x.2.1
    have h2 : ∫ t in a..x.1, ‖F t (ext u t) - F t (ext v t)‖ ≤
        ∫ t in a..x.1, L t * dist u v := by
      refine intervalIntegral.integral_mono_on x.2.1 (hiu.sub hiv).norm
        ((integrableOn_intervalIntegrable hL_int ha hx_unit).mul_const _) fun t ht => ?_
      have ht_unit : t ∈ I01 := hIcc_sub ⟨ht.1, le_trans ht.2 x.2.2⟩
      calc ‖F t (ext u t) - F t (ext v t)‖
          ≤ L t * ‖ext u t - ext v t‖ := hF_lip t ht_unit _ _
        _ ≤ L t * dist u v := by
            refine mul_le_mul_of_nonneg_left ?_ (hL_nn t ht_unit)
            rw [← dist_eq_norm]
            exact BoundedContinuousFunction.dist_coe_le_dist _
    have h3 : ∫ t in a..x.1, L t * dist u v ≤ (1 / 2 : ℝ) * dist u v := by
      rw [intervalIntegral.integral_mul_const]
      refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
      have hxb : 0 ≤ ∫ t in x.1..b, L t :=
        intervalIntegral.integral_nonneg x.2.2 fun t ht =>
          hL_nn t (hIcc_sub ⟨le_trans x.2.1 ht.1, ht.2⟩)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (integrableOn_intervalIntegrable hL_int ha hx_unit)
        (integrableOn_intervalIntegrable hL_int hx_unit hb)
      linarith
    calc ‖∫ t in a..x.1, (F t (ext u t) - F t (ext v t))‖
        ≤ ∫ t in a..x.1, ‖F t (ext u t) - F t (ext v t)‖ := h1
      _ ≤ ∫ t in a..x.1, L t * dist u v := h2
      _ ≤ (1 / 2 : ℝ) * dist u v := h3
  let u0 : BoundedContinuousFunction (Set.Icc a b) E :=
    BoundedContinuousFunction.const (Set.Icc a b) y_a
  obtain ⟨u, hu_fix, _, _⟩ := hT_contr.exists_fixedPoint u0 (edist_ne_top _ _)
  refine ⟨ext u, hext_cont u, fun x hx => ?_⟩
  have hfix_x : T u ⟨x, hx⟩ = u ⟨x, hx⟩ := congrFun (congrArg DFunLike.coe hu_fix) ⟨x, hx⟩
  change y_a + ∫ t in a..x, F t (ext u t) = u ⟨x, hx⟩ at hfix_x
  have hproj : ext u x = u ⟨x, hx⟩ := by
    simp [ext, Set.projIcc_of_mem hab hx]
  rw [hproj, ← hfix_x]

/-- Global existence of a continuous Volterra solution on `[0, 1]`. -/
lemma volterra_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → E} {L : ℝ → ℝ}
    (hF_int : ∀ u : ℝ → E, ContinuousOn u I01 →
      IntegrableOn (fun t => F t (u t)) I01 volume)
    (hL_int : IntegrableOn L I01 volume)
    (hL_nn : ∀ t ∈ I01, 0 ≤ L t)
    (hF_lip : ∀ t ∈ I01, ∀ u v : E, ‖F t u - F t v‖ ≤ L t * ‖u - v‖)
    (X₀ : E) :
    ∃ X : ℝ → E, Continuous X ∧
      ∀ x ∈ I01, X x = X₀ + ∫ t in 0..x, F t (X t) := by
  obtain ⟨M, hM_pos_nat, hM⟩ := exists_step_partition hL_int hL_nn
  have hM_pos : (0 : ℝ) < M := by positivity
  suffices h : ∀ k ≤ M, ∃ X : ℝ → E, Continuous X ∧
      ∀ x ∈ Set.Icc (0 : ℝ) ((k : ℝ) / M), X x = X₀ + ∫ t in 0..x, F t (X t) by
    obtain ⟨X, hX_cont, hX⟩ := h M le_rfl
    refine ⟨X, hX_cont, fun x hx => hX x ?_⟩
    simpa [div_self hM_pos.ne'] using hx
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => X₀, continuous_const, fun x hx => ?_⟩
    have hx0 : x = 0 := le_antisymm (by simpa using hx.2) hx.1
    subst hx0; simp
  | succ k ih =>
    intro hkM
    obtain ⟨X, hX_cont, hX⟩ := ih (Nat.le_of_succ_le hkM)
    have hk_lt : k < M := hkM
    set a : ℝ := (k : ℝ) / M
    set b : ℝ := ((k + 1 : ℕ) : ℝ) / M
    have ha : a ∈ I01 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hk_lt.le)⟩
    have hb : b ∈ I01 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hkM)⟩
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_pos.le
    obtain ⟨u, hu_cont, hu⟩ :=
      volterra_step_exists hF_int hL_int hL_nn hF_lip ha hb hab (hM k hk_lt) (X a)
    let Y : ℝ → E := fun x => if x ≤ a then X x else u x
    have hua : u a = X a := by simpa using hu a ⟨le_rfl, hab⟩
    have hY_cont : Continuous Y := by
      refine Continuous.if_le hX_cont hu_cont continuous_id continuous_const fun x hxa => ?_
      rw [hxa, hua]
    refine ⟨Y, hY_cont, fun x hx => ?_⟩
    have hY_eq_X : ∀ t ∈ Set.Icc (0 : ℝ) a, Y t = X t := fun t ht => if_pos ht.2
    have hY_eq_u : ∀ t ∈ Set.Icc a b, Y t = u t := by
      intro t ht
      by_cases hta : t ≤ a
      · have hteq : t = a := le_antisymm hta ht.1
        subst hteq; simp [Y, hua]
      · simp [Y, hta]
    by_cases hxa : x ≤ a
    · have hx_sub : x ∈ Set.Icc (0 : ℝ) a := ⟨hx.1, hxa⟩
      rw [hY_eq_X x hx_sub, hX x hx_sub]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hx.1] at ht
      rw [hY_eq_X t ⟨ht.1, le_trans ht.2 hxa⟩]
    · push Not at hxa
      have hx_ab : x ∈ Set.Icc a b := ⟨hxa.le, hx.2⟩
      rw [hY_eq_u x hx_ab, hu x hx_ab, hX a ⟨ha.1, le_rfl⟩, add_assoc]
      congr 1
      have h1 : ∫ t in (0 : ℝ)..a, F t (X t) = ∫ t in (0 : ℝ)..a, F t (Y t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le ha.1] at ht
        rw [hY_eq_X t ht]
      have h2 : ∫ t in a..x, F t (u t) = ∫ t in a..x, F t (Y t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hxa.le] at ht
        rw [hY_eq_u t ⟨ht.1, le_trans ht.2 hx.2⟩]
      rw [h1, h2]
      have hY_int := hF_int Y hY_cont.continuousOn
      exact intervalIntegral.integral_add_adjacent_intervals
        (integrableOn_intervalIntegrable hY_int ⟨le_rfl, zero_le_one⟩ ha)
        (integrableOn_intervalIntegrable hY_int ha ⟨le_trans ha.1 hxa.le, le_trans hx.2 hb.2⟩)

/-- Stability bound for two Volterra solutions on `[0, 1]` using a step partition for `L`. -/
lemma volterra_stability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₁ F₂ : ℝ → E → E} {L : ℝ → ℝ}
    (hL_int : IntegrableOn L I01 volume)
    (hL_nn : ∀ t ∈ I01, 0 ≤ L t)
    (hF₁_lip : ∀ t ∈ I01, ∀ u v : E, ‖F₁ t u - F₁ t v‖ ≤ L t * ‖u - v‖)
    {M : ℕ} (hM_pos_nat : 0 < M)
    (hM : ∀ k < M, ∫ t in ((k : ℝ) / M)..(((k + 1 : ℕ) : ℝ) / M), L t ≤ 1 / 2)
    {X₁ X₂ : ℝ → E}
    (hX₁_cont : ContinuousOn X₁ I01) (hX₂_cont : ContinuousOn X₂ I01)
    (hF₁_int : IntegrableOn (fun t => F₁ t (X₁ t)) I01 volume)
    (hF₁X₂_int : IntegrableOn (fun t => F₁ t (X₂ t)) I01 volume)
    (hF₂_int : IntegrableOn (fun t => F₂ t (X₂ t)) I01 volume)
    {X₀ : E}
    (hX₁ : ∀ x ∈ I01, X₁ x = X₀ + ∫ t in 0..x, F₁ t (X₁ t))
    (hX₂ : ∀ x ∈ I01, X₂ x = X₀ + ∫ t in 0..x, F₂ t (X₂ t))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∫ t in I01, ‖F₁ t (X₂ t) - F₂ t (X₂ t)‖ ≤ ε) :
    ∀ x ∈ I01, ‖X₁ x - X₂ x‖ ≤ 2 * ((2 : ℝ) ^ M - 1) * ε := by
  have hM_pos : (0 : ℝ) < M := by positivity
  suffices h : ∀ k ≤ M, ∀ x ∈ Set.Icc (0 : ℝ) ((k : ℝ) / M),
      ‖X₁ x - X₂ x‖ ≤ 2 * ((2 : ℝ) ^ k - 1) * ε by
    intro x hx
    exact h M le_rfl x (by simpa [div_self hM_pos.ne'] using hx)
  intro k
  induction k with
  | zero =>
    intro _ x hx
    have hx0 : x = 0 := le_antisymm (by simpa using hx.2) hx.1
    subst hx0
    have h01 : X₁ 0 = X₀ := by simpa using hX₁ 0 ⟨le_rfl, zero_le_one⟩
    have h02 : X₂ 0 = X₀ := by simpa using hX₂ 0 ⟨le_rfl, zero_le_one⟩
    rw [h01, h02]; simp
  | succ k ih =>
    intro hkM
    have hk_lt : k < M := hkM
    set a : ℝ := (k : ℝ) / M
    set b : ℝ := ((k + 1 : ℕ) : ℝ) / M
    have ha : a ∈ I01 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hk_lt.le)⟩
    have hb : b ∈ I01 :=
      ⟨by positivity, (div_le_one hM_pos).mpr (by exact_mod_cast hkM)⟩
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_pos.le
    have hIcc_sub : Set.Icc a b ⊆ I01 :=
      fun t ht => ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩
    have hB : ‖X₁ a - X₂ a‖ ≤ 2 * ((2 : ℝ) ^ k - 1) * ε :=
      ih (Nat.le_of_succ_le hkM) a ⟨ha.1, le_rfl⟩
    -- Maximize `‖X₁ x - X₂ x‖` on compact `[a, b]`
    have hnorm_cont : ContinuousOn (fun x => ‖X₁ x - X₂ x‖) (Set.Icc a b) :=
      ((hX₁_cont.mono hIcc_sub).sub (hX₂_cont.mono hIcc_sub)).norm
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hnorm_cont
    set S : ℝ := ‖X₁ x₀ - X₂ x₀‖
    have hS_le : ∀ t ∈ Set.Icc a b, ‖X₁ t - X₂ t‖ ≤ S := fun t ht => hx₀_max ht
    have hx₀_unit : x₀ ∈ I01 := hIcc_sub hx₀_mem
    -- Express `X₁ x₀ - X₂ x₀` via step from `a` to `x₀`
    have hstep_eq : X₁ x₀ - X₂ x₀ = (X₁ a - X₂ a) +
        ∫ t in a..x₀, (F₁ t (X₁ t) - F₂ t (X₂ t)) := by
      have h1 : X₁ x₀ = X₁ a + ∫ t in a..x₀, F₁ t (X₁ t) := by
        rw [hX₁ x₀ hx₀_unit, hX₁ a ha, add_assoc]
        congr 1
        exact (intervalIntegral.integral_add_adjacent_intervals
          (integrableOn_intervalIntegrable hF₁_int ⟨le_rfl, zero_le_one⟩ ha)
          (integrableOn_intervalIntegrable hF₁_int ha hx₀_unit)).symm
      have h2 : X₂ x₀ = X₂ a + ∫ t in a..x₀, F₂ t (X₂ t) := by
        rw [hX₂ x₀ hx₀_unit, hX₂ a ha, add_assoc]
        congr 1
        exact (intervalIntegral.integral_add_adjacent_intervals
          (integrableOn_intervalIntegrable hF₂_int ⟨le_rfl, zero_le_one⟩ ha)
          (integrableOn_intervalIntegrable hF₂_int ha hx₀_unit)).symm
      rw [h1, h2, intervalIntegral.integral_sub
        (integrableOn_intervalIntegrable hF₁_int ha hx₀_unit)
        (integrableOn_intervalIntegrable hF₂_int ha hx₀_unit)]
      abel
    have hS_bound : S ≤ ‖X₁ a - X₂ a‖ + (1 / 2) * S + ε := by
      have htri : S ≤ ‖X₁ a - X₂ a‖ + ‖∫ t in a..x₀, (F₁ t (X₁ t) - F₂ t (X₂ t))‖ := by
        dsimp only [S]; rw [hstep_eq]; exact norm_add_le _ _
      have hint1 : ‖∫ t in a..x₀, (F₁ t (X₁ t) - F₂ t (X₂ t))‖ ≤
          ∫ t in a..x₀, ‖F₁ t (X₁ t) - F₂ t (X₂ t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx₀_mem.1
      have hF_sub_int : IntervalIntegrable (fun t => ‖F₁ t (X₁ t) - F₂ t (X₂ t)‖) volume a x₀ :=
        ((integrableOn_intervalIntegrable hF₁_int ha hx₀_unit).sub
          (integrableOn_intervalIntegrable hF₂_int ha hx₀_unit)).norm
      have hRHS_int : IntervalIntegrable
          (fun t => L t * S + ‖F₁ t (X₂ t) - F₂ t (X₂ t)‖) volume a x₀ :=
        ((integrableOn_intervalIntegrable hL_int ha hx₀_unit).mul_const S).add
          ((integrableOn_intervalIntegrable hF₁X₂_int ha hx₀_unit).sub
            (integrableOn_intervalIntegrable hF₂_int ha hx₀_unit)).norm
      have hint2 : ∫ t in a..x₀, ‖F₁ t (X₁ t) - F₂ t (X₂ t)‖ ≤
          ∫ t in a..x₀, (L t * S + ‖F₁ t (X₂ t) - F₂ t (X₂ t)‖) := by
        refine intervalIntegral.integral_mono_on hx₀_mem.1 hF_sub_int hRHS_int fun t ht => ?_
        have ht_ab : t ∈ Set.Icc a b := ⟨ht.1, le_trans ht.2 hx₀_mem.2⟩
        have ht_unit : t ∈ I01 := hIcc_sub ht_ab
        calc ‖F₁ t (X₁ t) - F₂ t (X₂ t)‖
            = ‖(F₁ t (X₁ t) - F₁ t (X₂ t)) + (F₁ t (X₂ t) - F₂ t (X₂ t))‖ := by
                congr 1; abel
          _ ≤ ‖F₁ t (X₁ t) - F₁ t (X₂ t)‖ + ‖F₁ t (X₂ t) - F₂ t (X₂ t)‖ := norm_add_le _ _
          _ ≤ L t * ‖X₁ t - X₂ t‖ + ‖F₁ t (X₂ t) - F₂ t (X₂ t)‖ := by
                gcongr; exact hF₁_lip t ht_unit _ _
          _ ≤ L t * S + ‖F₁ t (X₂ t) - F₂ t (X₂ t)‖ := by
                gcongr
                · exact hL_nn t ht_unit
                · exact hS_le t ht_ab
      have hint3 : ∫ t in a..x₀, (L t * S + ‖F₁ t (X₂ t) - F₂ t (X₂ t)‖) =
          (∫ t in a..x₀, L t) * S + ∫ t in a..x₀, ‖F₁ t (X₂ t) - F₂ t (X₂ t)‖ := by
        rw [intervalIntegral.integral_add
          ((integrableOn_intervalIntegrable hL_int ha hx₀_unit).mul_const S)
          (((integrableOn_intervalIntegrable hF₁X₂_int ha hx₀_unit).sub
            (integrableOn_intervalIntegrable hF₂_int ha hx₀_unit)).norm),
          intervalIntegral.integral_mul_const]
      have hL_le : ∫ t in a..x₀, L t ≤ 1 / 2 := by
        have hxb : 0 ≤ ∫ t in x₀..b, L t :=
          intervalIntegral.integral_nonneg hx₀_mem.2 fun t ht =>
            hL_nn t (hIcc_sub ⟨le_trans hx₀_mem.1 ht.1, ht.2⟩)
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (integrableOn_intervalIntegrable hL_int ha hx₀_unit)
          (integrableOn_intervalIntegrable hL_int hx₀_unit hb)
        linarith [hM k hk_lt]
      have herr_le : ∫ t in a..x₀, ‖F₁ t (X₂ t) - F₂ t (X₂ t)‖ ≤ ε := by
        rw [intervalIntegral.integral_of_le hx₀_mem.1]
        have hsub : Set.Ioc a x₀ ⊆ I01 := fun t ht =>
          hIcc_sub ⟨ht.1.le, le_trans ht.2 hx₀_mem.2⟩
        calc ∫ t in Set.Ioc a x₀, ‖F₁ t (X₂ t) - F₂ t (X₂ t)‖
            ≤ ∫ t in I01, ‖F₁ t (X₂ t) - F₂ t (X₂ t)‖ :=
              setIntegral_mono_set (hF₁X₂_int.sub hF₂_int).norm
                (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall hsub)
          _ ≤ ε := hdiff
      have hS_nn : 0 ≤ S := norm_nonneg _
      have hLS : (∫ t in a..x₀, L t) * S ≤ (1 / 2) * S :=
        mul_le_mul_of_nonneg_right hL_le hS_nn
      linarith
    have hS_final : S ≤ 2 * ((2 : ℝ) ^ (k + 1) - 1) * ε := by
      have : S ≤ 2 * (‖X₁ a - X₂ a‖ + ε) := by linarith
      calc S ≤ 2 * (‖X₁ a - X₂ a‖ + ε) := this
        _ ≤ 2 * (2 * ((2 : ℝ) ^ k - 1) * ε + ε) := by linarith
        _ = 2 * ((2 : ℝ) ^ (k + 1) - 1) * ε := by ring
    intro x hx
    by_cases hxa : x ≤ a
    · calc ‖X₁ x - X₂ x‖ ≤ 2 * ((2 : ℝ) ^ k - 1) * ε :=
            ih (Nat.le_of_succ_le hkM) x ⟨hx.1, hxa⟩
        _ ≤ 2 * ((2 : ℝ) ^ (k + 1) - 1) * ε := by
            have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
              rw [pow_succ]; linarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
            nlinarith
    · exact (hS_le x ⟨le_of_not_ge hxa, hx.2⟩).trans hS_final

lemma volterra_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {L : ℝ → ℝ}
    (hL_int : IntegrableOn L I01 volume)
    (hL_nn : ∀ t ∈ I01, 0 ≤ L t)
    (hF_lip : ∀ t ∈ I01, ∀ u v : E, ‖F t u - F t v‖ ≤ L t * ‖u - v‖)
    {X₁ X₂ : ℝ → E}
    (hX₁_cont : ContinuousOn X₁ I01) (hX₂_cont : ContinuousOn X₂ I01)
    (hF₁_int : IntegrableOn (fun t => F t (X₁ t)) I01 volume)
    (hF₂_int : IntegrableOn (fun t => F t (X₂ t)) I01 volume)
    {X₀ : E}
    (hX₁ : ∀ x ∈ I01, X₁ x = X₀ + ∫ t in 0..x, F t (X₁ t))
    (hX₂ : ∀ x ∈ I01, X₂ x = X₀ + ∫ t in 0..x, F t (X₂ t)) :
    ∀ x ∈ I01, X₁ x = X₂ x := by
  obtain ⟨M, hM_pos, hM⟩ := exists_step_partition hL_int hL_nn
  have hstab := volterra_stability hL_int hL_nn hF_lip hM_pos hM
    hX₁_cont hX₂_cont hF₁_int hF₂_int hF₂_int hX₁ hX₂ le_rfl (by simp)
  intro x hx
  have hle : ‖X₁ x - X₂ x‖ ≤ 0 := by simpa using hstab x hx
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)


lemma integrableOn_const_I01 (c : ℝ) : IntegrableOn (fun _ => c) I01 volume :=
  continuousOn_const.integrableOn_Icc

lemma abs_sin_sub_sin_le (u v : ℝ) : |Real.sin u - Real.sin v| ≤ |u - v| := by
  have h : ‖Real.sin u - Real.sin v‖ ≤ (1 : ℝ) * ‖u - v‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (Real.hasDerivAt_sin x).hasDerivWithinAt) (fun x _ => ?_) convex_univ
      (Set.mem_univ v) (Set.mem_univ u)
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x
  simpa [Real.norm_eq_abs] using h

lemma abs_cos_sub_cos_le (u v : ℝ) : |Real.cos u - Real.cos v| ≤ |u - v| := by
  have h : ‖Real.cos u - Real.cos v‖ ≤ (1 : ℝ) * ‖u - v‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt) (fun x _ => ?_) convex_univ
      (Set.mem_univ v) (Set.mem_univ u)
    simpa [Real.norm_eq_abs, abs_neg] using Real.abs_sin_le_one x
  simpa [Real.norm_eq_abs] using h

/-! ### Section 3: Sturm-Liouville IVP, Prüfer Angle Theory, and Eigenvalue Bijection -/

/-- Right-hand side of the linear Sturm-Liouville system `(y, z)' = (z, (q - λ) y)`. -/
def slF (q : ℝ → ℝ) (lam : ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, (q t - lam) * p.1)

def slL (q : ℝ → ℝ) (lam : ℝ) (t : ℝ) : ℝ :=
  1 + |q t - lam|

lemma slL_nonneg (q : ℝ → ℝ) (lam t : ℝ) : 0 ≤ slL q lam t := by
  dsimp only [slL]; linarith [abs_nonneg (q t - lam)]

lemma slL_integrableOn {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    IntegrableOn (slL q lam) I01 volume :=
  (integrableOn_const_I01 1).add (hq.sub (integrableOn_const_I01 lam)).abs

lemma slF_integrableOn {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ)
    {u : ℝ → ℝ × ℝ} (hu : ContinuousOn u I01) :
    IntegrableOn (fun t => slF q lam t (u t)) I01 volume := by
  have h1 : IntegrableOn (fun t => (u t).2) I01 volume :=
    (continuous_snd.comp_continuousOn hu).integrableOn_Icc
  have h2 : IntegrableOn (fun t => (q t - lam) * (u t).1) I01 volume :=
    integrableOn_mul_continuousOn (hq.sub (integrableOn_const_I01 lam))
      (continuous_fst.comp_continuousOn hu)
  exact h1.prodMk h2

lemma slF_lip (q : ℝ → ℝ) (lam t : ℝ) (u v : ℝ × ℝ) :
    ‖slF q lam t u - slF q lam t v‖ ≤ slL q lam t * ‖u - v‖ := by
  rw [Prod.norm_def, max_le_iff]
  have h1 : ‖(u - v).1‖ ≤ ‖u - v‖ := norm_fst_le (u - v)
  have h2 : ‖(u - v).2‖ ≤ ‖u - v‖ := norm_snd_le (u - v)
  have hnn : 0 ≤ ‖u - v‖ := norm_nonneg _
  constructor
  · change ‖u.2 - v.2‖ ≤ (1 + |q t - lam|) * ‖u - v‖
    have h2' : ‖u.2 - v.2‖ ≤ ‖u - v‖ := h2
    nlinarith [abs_nonneg (q t - lam)]
  · change ‖(q t - lam) * u.1 - (q t - lam) * v.1‖ ≤ (1 + |q t - lam|) * ‖u - v‖
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    have h1' : |u.1 - v.1| ≤ ‖u - v‖ := by simpa [Real.norm_eq_abs] using h1
    nlinarith [abs_nonneg (q t - lam)]

noncomputable def slSol (q : ℝ → ℝ) (hq : IntegrableOn q I01 volume) (lam : ℝ) : ℝ → ℝ × ℝ :=
  Classical.choose <| volterra_exists
    (F := slF q lam) (L := slL q lam)
    (fun _ hu => slF_integrableOn hq lam hu)
    (slL_integrableOn hq lam)
    (fun t _ => slL_nonneg q lam t)
    (fun t _ u v => slF_lip q lam t u v)
    (0, 1)

lemma slSol_continuous {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    Continuous (slSol q hq lam) :=
  (Classical.choose_spec <| volterra_exists
    (F := slF q lam) (L := slL q lam)
    (fun _ hu => slF_integrableOn hq lam hu)
    (slL_integrableOn hq lam)
    (fun t _ => slL_nonneg q lam t)
    (fun t _ u v => slF_lip q lam t u v)
    (0, 1)).1

lemma slSol_eq {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    ∀ x ∈ I01, slSol q hq lam x = (0, 1) + ∫ t in 0..x, slF q lam t (slSol q hq lam t) :=
  (Classical.choose_spec <| volterra_exists
    (F := slF q lam) (L := slL q lam)
    (fun _ hu => slF_integrableOn hq lam hu)
    (slL_integrableOn hq lam)
    (fun t _ => slL_nonneg q lam t)
    (fun t _ u v => slF_lip q lam t u v)
    (0, 1)).2

noncomputable def slY (q : ℝ → ℝ) (hq : IntegrableOn q I01 volume) (lam : ℝ) (x : ℝ) : ℝ :=
  (slSol q hq lam x).1

noncomputable def slZ (q : ℝ → ℝ) (hq : IntegrableOn q I01 volume) (lam : ℝ) (x : ℝ) : ℝ :=
  (slSol q hq lam x).2

lemma slY_continuous {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    Continuous (slY q hq lam) := continuous_fst.comp (slSol_continuous hq lam)

lemma slZ_continuous {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    Continuous (slZ q hq lam) := continuous_snd.comp (slSol_continuous hq lam)

lemma slYZ_eq {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    ∀ x ∈ I01,
      slY q hq lam x = (∫ t in 0..x, slZ q hq lam t) ∧
      slZ q hq lam x = 1 + ∫ t in 0..x, (q t - lam) * slY q hq lam t := by
  intro x hx
  have h := slSol_eq hq lam x hx
  have hi : IntervalIntegrable (fun t => slF q lam t (slSol q hq lam t)) volume 0 x :=
    integrableOn_intervalIntegrable
      (slF_integrableOn hq lam (slSol_continuous hq lam).continuousOn)
      ⟨le_rfl, zero_le_one⟩ hx
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hi
  have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hi
  constructor
  · have h1 := congrArg Prod.fst h
    simp only [Prod.fst_add] at h1
    change slY q hq lam x = 0 + (∫ t in 0..x, slF q lam t (slSol q hq lam t)).1 at h1
    rw [zero_add] at h1
    simpa [slF, slZ] using h1.trans hfst.symm
  · have h2 := congrArg Prod.snd h
    simp only [Prod.snd_add] at h2
    change slZ q hq lam x = 1 + (∫ t in 0..x, slF q lam t (slSol q hq lam t)).2 at h2
    simpa [slF, slY] using h2.trans (congrArg (1 + ·) hsnd.symm)

lemma slYZ_unique {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ)
    {y z : ℝ → ℝ} (hy : ContinuousOn y I01) (hz : ContinuousOn z I01)
    (heq : ∀ x ∈ I01,
      y x = (∫ t in 0..x, z t) ∧ z x = 1 + ∫ t in 0..x, (q t - lam) * y t) :
    ∀ x ∈ I01, y x = slY q hq lam x ∧ z x = slZ q hq lam x := by
  let X : ℝ → ℝ × ℝ := fun x => (y x, z x)
  have hX_cont : ContinuousOn X I01 := hy.prodMk hz
  have hX_eq : ∀ x ∈ I01, X x = (0, 1) + ∫ t in 0..x, slF q lam t (X t) := by
    intro x hx
    have hi : IntervalIntegrable (fun t => slF q lam t (X t)) volume 0 x :=
      integrableOn_intervalIntegrable (slF_integrableOn hq lam hX_cont) ⟨le_rfl, zero_le_one⟩ hx
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hi
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hi
    apply Prod.ext
    · simp only [Prod.fst_add, zero_add]
      change y x = (∫ t in 0..x, slF q lam t (X t)).1
      rw [(heq x hx).1]
      simpa [slF, X] using hfst
    · simp only [Prod.snd_add]
      change z x = 1 + (∫ t in 0..x, slF q lam t (X t)).2
      rw [(heq x hx).2]
      simpa [slF, X] using hsnd
  have huniq := volterra_unique (L := slL q lam) (F := slF q lam)
    (slL_integrableOn hq lam) (fun t _ => slL_nonneg q lam t) (fun t _ u v => slF_lip q lam t u v)
    hX_cont (slSol_continuous hq lam).continuousOn
    (slF_integrableOn hq lam hX_cont)
    (slF_integrableOn hq lam (slSol_continuous hq lam).continuousOn)
    hX_eq (slSol_eq hq lam)
  intro x hx
  have h := huniq x hx
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

lemma isDirichletEigenvalue_iff_slY_one_eq_zero {q : ℝ → ℝ}
    (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    IsDirichletEigenvalue q lam ↔ slY q hq lam 1 = 0 := by
  constructor
  · rintro ⟨y, z, hy, hz, hy1, heq⟩
    have h := (slYZ_unique hq lam hy hz heq 1 ⟨zero_le_one, le_rfl⟩).1
    linarith
  · intro h1
    exact ⟨slY q hq lam, slZ q hq lam, (slY_continuous hq lam).continuousOn,
      (slZ_continuous hq lam).continuousOn, h1, slYZ_eq hq lam⟩

/-! #### Prüfer angle and amplitude -/

noncomputable def pruferF (q : ℝ → ℝ) (lam : ℝ) (t : ℝ) (θ : ℝ) : ℝ :=
  1 + (lam - q t - 1) * (Real.sin θ) ^ 2

def pruferL (q : ℝ → ℝ) (lam : ℝ) (t : ℝ) : ℝ :=
  2 * (1 + |lam - q t|)

lemma pruferF_eq_cos_sin (q : ℝ → ℝ) (lam t θ : ℝ) :
    pruferF q lam t θ = (Real.cos θ) ^ 2 + (lam - q t) * (Real.sin θ) ^ 2 := by
  dsimp only [pruferF]
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith

lemma pruferL_nonneg (q : ℝ → ℝ) (lam t : ℝ) : 0 ≤ pruferL q lam t := by
  dsimp only [pruferL]; linarith [abs_nonneg (lam - q t)]

lemma pruferL_integrableOn {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    IntegrableOn (pruferL q lam) I01 volume :=
  ((integrableOn_const_I01 1).add ((integrableOn_const_I01 lam).sub hq).abs).const_mul 2

lemma pruferF_integrableOn {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ)
    {u : ℝ → ℝ} (hu : ContinuousOn u I01) :
    IntegrableOn (fun t => pruferF q lam t (u t)) I01 volume := by
  refine (integrableOn_const_I01 1).add ?_
  exact integrableOn_mul_continuousOn (((integrableOn_const_I01 lam).sub hq).sub (integrableOn_const_I01 1))
    ((Real.continuous_sin.comp_continuousOn hu).pow 2)

lemma abs_sin_sq_sub_sin_sq_le (u v : ℝ) :
    |(Real.sin u) ^ 2 - (Real.sin v) ^ 2| ≤ 2 * |u - v| := by
  have hfac : (Real.sin u) ^ 2 - (Real.sin v) ^ 2 =
      (Real.sin u + Real.sin v) * (Real.sin u - Real.sin v) := by ring
  rw [hfac, abs_mul]
  have hsum : |Real.sin u + Real.sin v| ≤ 2 := by
    calc |Real.sin u + Real.sin v| ≤ |Real.sin u| + |Real.sin v| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one u) (Real.abs_sin_le_one v)
      _ = 2 := by norm_num
  have hlip : |Real.sin u - Real.sin v| ≤ |u - v| := abs_sin_sub_sin_le u v
  calc |Real.sin u + Real.sin v| * |Real.sin u - Real.sin v|
      ≤ 2 * |u - v| := mul_le_mul hsum hlip (abs_nonneg _) (by norm_num)

lemma pruferF_lip (q : ℝ → ℝ) (lam t u v : ℝ) :
    ‖pruferF q lam t u - pruferF q lam t v‖ ≤ pruferL q lam t * ‖u - v‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  dsimp only [pruferF, pruferL]
  have hsub : 1 + (lam - q t - 1) * Real.sin u ^ 2 - (1 + (lam - q t - 1) * Real.sin v ^ 2) =
      (lam - q t - 1) * (Real.sin u ^ 2 - Real.sin v ^ 2) := by ring
  rw [hsub, abs_mul]
  have h1 : |lam - q t - 1| ≤ 1 + |lam - q t| := by
    calc |lam - q t - 1| = |(lam - q t) + (-1)| := by ring_nf
      _ ≤ |lam - q t| + |-1| := abs_add_le _ _
      _ = 1 + |lam - q t| := by simp [add_comm]
  have h2 := abs_sin_sq_sub_sin_sq_le u v
  calc |lam - q t - 1| * |Real.sin u ^ 2 - Real.sin v ^ 2|
      ≤ (1 + |lam - q t|) * (2 * |u - v|) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by linarith [abs_nonneg (lam - q t)])
    _ = 2 * (1 + |lam - q t|) * |u - v| := by ring

noncomputable def pruferTheta (q : ℝ → ℝ) (hq : IntegrableOn q I01 volume) (lam : ℝ) : ℝ → ℝ :=
  Classical.choose <| volterra_exists
    (F := pruferF q lam) (L := pruferL q lam)
    (fun _ hu => pruferF_integrableOn hq lam hu)
    (pruferL_integrableOn hq lam)
    (fun t _ => pruferL_nonneg q lam t)
    (fun t _ u v => pruferF_lip q lam t u v)
    (0 : ℝ)

lemma pruferTheta_continuous {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    Continuous (pruferTheta q hq lam) :=
  (Classical.choose_spec <| volterra_exists
    (F := pruferF q lam) (L := pruferL q lam)
    (fun _ hu => pruferF_integrableOn hq lam hu)
    (pruferL_integrableOn hq lam)
    (fun t _ => pruferL_nonneg q lam t)
    (fun t _ u v => pruferF_lip q lam t u v)
    (0 : ℝ)).1

lemma pruferTheta_eq {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    ∀ x ∈ I01, pruferTheta q hq lam x =
      ∫ t in 0..x, pruferF q lam t (pruferTheta q hq lam t) := by
  have h : ∀ x ∈ I01, pruferTheta q hq lam x =
      (0 : ℝ) + ∫ t in 0..x, pruferF q lam t (pruferTheta q hq lam t) :=
    (Classical.choose_spec <| volterra_exists
      (F := pruferF q lam) (L := pruferL q lam)
      (fun _ hu => pruferF_integrableOn hq lam hu)
      (pruferL_integrableOn hq lam)
      (fun t _ => pruferL_nonneg q lam t)
      (fun t _ u v => pruferF_lip q lam t u v)
      (0 : ℝ)).2
  intro x hx
  simpa only [zero_add] using h x hx

lemma pruferTheta_zero {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    pruferTheta q hq lam 0 = 0 := by
  simpa using pruferTheta_eq hq lam 0 ⟨le_rfl, zero_le_one⟩

noncomputable def pruferU (q : ℝ → ℝ) (hq : IntegrableOn q I01 volume) (lam : ℝ) (x : ℝ) : ℝ :=
  ∫ t in 0..x, (1 + q t - lam) * Real.sin (pruferTheta q hq lam t) *
    Real.cos (pruferTheta q hq lam t)

noncomputable def pruferRho (q : ℝ → ℝ) (hq : IntegrableOn q I01 volume) (lam : ℝ) (x : ℝ) : ℝ :=
  Real.exp (pruferU q hq lam x)

lemma pruferRho_pos {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam x : ℝ) :
    0 < pruferRho q hq lam x := Real.exp_pos _

/-- Continuity of `lam ↦ pruferTheta q hq lam x` (in fact globally Lipschitz in `lam` near `lam₀`). -/
lemma pruferTheta_continuous_in_lam {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) :
    Continuous (fun lam => pruferTheta q hq lam 1) := by
  rw [Metric.continuous_iff]
  intro lam₀ ε hε
  obtain ⟨M, hM_pos, hM⟩ := exists_step_partition (pruferL_integrableOn hq lam₀)
    (fun t _ => pruferL_nonneg q lam₀ t)
  set C : ℝ := 2 * ((2 : ℝ) ^ M - 1) + 1
  have hC_pos : 0 < C := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    linarith
  refine ⟨ε / C, div_pos hε hC_pos, fun lam hlam => ?_⟩
  rw [Real.dist_eq] at hlam ⊢
  have hstab := volterra_stability (L := pruferL q lam₀) (F₁ := pruferF q lam₀) (F₂ := pruferF q lam)
    (pruferL_integrableOn hq lam₀) (fun t _ => pruferL_nonneg q lam₀ t)
    (fun t _ u v => pruferF_lip q lam₀ t u v) hM_pos hM
    (pruferTheta_continuous hq lam₀).continuousOn (pruferTheta_continuous hq lam).continuousOn
    (pruferF_integrableOn hq lam₀ (pruferTheta_continuous hq lam₀).continuousOn)
    (pruferF_integrableOn hq lam₀ (pruferTheta_continuous hq lam).continuousOn)
    (pruferF_integrableOn hq lam (pruferTheta_continuous hq lam).continuousOn)
    (fun x hx => by rw [zero_add]; exact pruferTheta_eq hq lam₀ x hx)
    (fun x hx => by rw [zero_add]; exact pruferTheta_eq hq lam x hx)
    (abs_nonneg (lam - lam₀))
    (by
      have hbd : ∀ t ∈ I01,
          ‖pruferF q lam₀ t (pruferTheta q hq lam t) - pruferF q lam t (pruferTheta q hq lam t)‖ ≤
            |lam - lam₀| := by
        intro t _
        rw [Real.norm_eq_abs]
        dsimp only [pruferF]
        have heq : 1 + (lam₀ - q t - 1) * Real.sin (pruferTheta q hq lam t) ^ 2 -
            (1 + (lam - q t - 1) * Real.sin (pruferTheta q hq lam t) ^ 2) =
            -(lam - lam₀) * Real.sin (pruferTheta q hq lam t) ^ 2 := by ring
        rw [heq, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (Real.sin _))]
        have hsq : Real.sin (pruferTheta q hq lam t) ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (pruferTheta q hq lam t),
            sq_nonneg (Real.cos (pruferTheta q hq lam t))]
        nlinarith [abs_nonneg (lam - lam₀)]
      calc ∫ t in I01,
            ‖pruferF q lam₀ t (pruferTheta q hq lam t) - pruferF q lam t (pruferTheta q hq lam t)‖
          ≤ ∫ _t in I01, |lam - lam₀| := by
            refine setIntegral_mono_on ?_ (integrableOn_const_I01 _) measurableSet_Icc hbd
            exact ((pruferF_integrableOn hq lam₀ (pruferTheta_continuous hq lam).continuousOn).sub
              (pruferF_integrableOn hq lam (pruferTheta_continuous hq lam).continuousOn)).norm
        _ = |lam - lam₀| := by simp [I01])
  have h1 := hstab 1 ⟨zero_le_one, le_rfl⟩
  rw [Real.norm_eq_abs, abs_sub_comm] at h1
  calc |pruferTheta q hq lam 1 - pruferTheta q hq lam₀ 1|
      ≤ 2 * ((2 : ℝ) ^ M - 1) * |lam - lam₀| := h1
    _ ≤ C * |lam - lam₀| := by
        gcongr; linarith
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hlam hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- `L¹` stability for `pruferTheta`: if `∫ |q - q'| ≤ ε`, then `|θ_q - θ_{q'}| ≤ C_q * ε` on `I01`. -/
lemma pruferTheta_L1_stability {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q' : ℝ → ℝ} (hq' : IntegrableOn q' I01 volume),
      ∀ x ∈ I01, |pruferTheta q hq lam x - pruferTheta q' hq' lam x| ≤
        C * ∫ t in I01, |q t - q' t| := by
  obtain ⟨M, hM_pos, hM⟩ := exists_step_partition (pruferL_integrableOn hq lam)
    (fun t _ => pruferL_nonneg q lam t)
  refine ⟨2 * ((2 : ℝ) ^ M - 1), by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num); linarith, ?_⟩
  intro q' hq'
  have hstab := volterra_stability (L := pruferL q lam) (F₁ := pruferF q lam) (F₂ := pruferF q' lam)
    (pruferL_integrableOn hq lam) (fun t _ => pruferL_nonneg q lam t)
    (fun t _ u v => pruferF_lip q lam t u v) hM_pos hM
    (pruferTheta_continuous hq lam).continuousOn (pruferTheta_continuous hq' lam).continuousOn
    (pruferF_integrableOn hq lam (pruferTheta_continuous hq lam).continuousOn)
    (pruferF_integrableOn hq lam (pruferTheta_continuous hq' lam).continuousOn)
    (pruferF_integrableOn hq' lam (pruferTheta_continuous hq' lam).continuousOn)
    (fun x hx => by rw [zero_add]; exact pruferTheta_eq hq lam x hx)
    (fun x hx => by rw [zero_add]; exact pruferTheta_eq hq' lam x hx)
    (setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _)
    (by
      refine setIntegral_mono_on ?_ (hq.sub hq').abs measurableSet_Icc fun t _ => ?_
      · exact ((pruferF_integrableOn hq lam (pruferTheta_continuous hq' lam).continuousOn).sub
          (pruferF_integrableOn hq' lam (pruferTheta_continuous hq' lam).continuousOn)).norm
      · rw [Real.norm_eq_abs]
        dsimp only [pruferF]
        have heq : 1 + (lam - q t - 1) * Real.sin (pruferTheta q' hq' lam t) ^ 2 -
            (1 + (lam - q' t - 1) * Real.sin (pruferTheta q' hq' lam t) ^ 2) =
            -(q t - q' t) * Real.sin (pruferTheta q' hq' lam t) ^ 2 := by ring
        rw [heq, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (Real.sin _))]
        have hsq : Real.sin (pruferTheta q' hq' lam t) ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (pruferTheta q' hq' lam t),
            sq_nonneg (Real.cos (pruferTheta q' hq' lam t))]
        change |q t - q' t| * Real.sin (pruferTheta q' hq' lam t) ^ 2 ≤ |q t - q' t|
        nlinarith [abs_nonneg (q t - q' t)])
  intro x hx
  simpa [Real.norm_eq_abs] using hstab x hx

/-- `L¹` stability for `slSol`: if `∫ |q - q'| ≤ 1/4`, then `‖slSol q' - slSol q‖ ≤ C * ∫ |q - q'|`. -/
lemma slSol_L1_stability {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q' : ℝ → ℝ} (hq' : IntegrableOn q' I01 volume),
      ∫ t in I01, |q t - q' t| ≤ 1 / 4 →
      ∀ x ∈ I01, ‖slSol q' hq' lam x - slSol q hq lam x‖ ≤ C * ∫ t in I01, |q t - q' t| := by
  -- Partition `[0, 1]` for `2 * slL q lam` so each subinterval has `∫ slL q lam ≤ 1/4`.
  obtain ⟨M, hM_pos, hM⟩ := exists_step_partition
    ((slL_integrableOn hq lam).const_mul 2)
    (fun t _ => by linarith [slL_nonneg q lam t])
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (slY_continuous hq lam).continuousOn
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨2 * ((2 : ℝ) ^ M - 1) * B, by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num); positivity, ?_⟩
  intro q' hq' hsmall
  have hM_pos_r : (0 : ℝ) < M := by positivity
  have hM' : ∀ k < M, ∫ t in ((k : ℝ) / M)..(((k + 1 : ℕ) : ℝ) / M), slL q' lam t ≤ 1 / 2 := by
    intro k hk
    set a : ℝ := (k : ℝ) / M
    set b : ℝ := ((k + 1 : ℕ) : ℝ) / M
    have ha : a ∈ I01 := ⟨by positivity, (div_le_one hM_pos_r).mpr (by exact_mod_cast hk.le)⟩
    have hb : b ∈ I01 := ⟨by positivity, (div_le_one hM_pos_r).mpr (by exact_mod_cast hk)⟩
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hM_pos_r.le
    have htri : ∫ t in a..b, slL q' lam t ≤
        (∫ t in a..b, slL q lam t) + ∫ t in a..b, |q t - q' t| := by
      rw [← intervalIntegral.integral_add
        (integrableOn_intervalIntegrable (slL_integrableOn hq lam) ha hb)
        (integrableOn_intervalIntegrable (show IntegrableOn (fun t => |q t - q' t|) I01 volume from (hq.sub hq').abs) ha hb)]
      refine intervalIntegral.integral_mono_on hab
        (integrableOn_intervalIntegrable (slL_integrableOn hq' lam) ha hb)
        ((integrableOn_intervalIntegrable (slL_integrableOn hq lam) ha hb).add
          (integrableOn_intervalIntegrable (show IntegrableOn (fun t => |q t - q' t|) I01 volume from (hq.sub hq').abs) ha hb)) fun t _ => ?_
      dsimp only [slL]
      have : |q' t - lam| ≤ |q t - lam| + |q t - q' t| := by
        calc |q' t - lam| = |(q t - lam) - (q t - q' t)| := by ring_nf
          _ ≤ |q t - lam| + |q t - q' t| := abs_sub _ _
      linarith
    have hq_quarter : ∫ t in a..b, slL q lam t ≤ 1 / 4 := by
      have h2 := hM k hk
      rw [intervalIntegral.integral_const_mul] at h2
      linarith
    have hdiff_quarter : ∫ t in a..b, |q t - q' t| ≤ 1 / 4 := by
      rw [intervalIntegral.integral_of_le hab]
      have hsub : Set.Ioc a b ⊆ I01 := fun t ht => ⟨le_trans ha.1 ht.1.le, le_trans ht.2 hb.2⟩
      exact (setIntegral_mono_set (hq.sub hq').abs
        (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hsub)).trans hsmall
    linarith
  have hstab := volterra_stability (L := slL q' lam) (F₁ := slF q' lam) (F₂ := slF q lam)
    (slL_integrableOn hq' lam) (fun t _ => slL_nonneg q' lam t)
    (fun t _ u v => slF_lip q' lam t u v) hM_pos hM'
    (slSol_continuous hq' lam).continuousOn (slSol_continuous hq lam).continuousOn
    (slF_integrableOn hq' lam (slSol_continuous hq' lam).continuousOn)
    (slF_integrableOn hq' lam (slSol_continuous hq lam).continuousOn)
    (slF_integrableOn hq lam (slSol_continuous hq lam).continuousOn)
    (slSol_eq hq' lam) (slSol_eq hq lam)
    (mul_nonneg hB_nn (setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _))
    (by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ ((hq.sub hq').abs.const_mul B) measurableSet_Icc fun t ht => ?_
      · exact ((slF_integrableOn hq' lam (slSol_continuous hq lam).continuousOn).sub
          (slF_integrableOn hq lam (slSol_continuous hq lam).continuousOn)).norm
      · rw [Prod.norm_def, max_le_iff]
        have hY_le : |slY q hq lam t| ≤ B := by simpa [Real.norm_eq_abs] using hB t ht
        constructor
        · change ‖slZ q hq lam t - slZ q hq lam t‖ ≤ B * |q t - q' t|
          rw [sub_self, norm_zero]
          exact mul_nonneg hB_nn (abs_nonneg _)
        · change ‖(q' t - lam) * slY q hq lam t - (q t - lam) * slY q hq lam t‖ ≤ B * |q t - q' t|
          have heq : (q' t - lam) * slY q hq lam t - (q t - lam) * slY q hq lam t =
              -(q t - q' t) * slY q hq lam t := by ring
          rw [heq, Real.norm_eq_abs, abs_mul, abs_neg]
          calc |q t - q' t| * |slY q hq lam t| ≤ |q t - q' t| * B :=
                mul_le_mul_of_nonneg_left hY_le (abs_nonneg _)
            _ = B * |q t - q' t| := mul_comm _ _)
  intro x hx
  calc ‖slSol q' hq' lam x - slSol q hq lam x‖
      ≤ 2 * ((2 : ℝ) ^ M - 1) * (B * ∫ t in I01, |q t - q' t|) := hstab x hx
    _ = 2 * ((2 : ℝ) ^ M - 1) * B * ∫ t in I01, |q t - q' t| := by ring

/-- Polar identity for continuous potentials via ordinary `HasDerivAt` + FTC. -/
lemma slYZ_eq_prufer_of_continuous {q : ℝ → ℝ} (hq_cont : Continuous q) (lam : ℝ) :
    ∀ x ∈ I01,
      slY q hq_cont.continuousOn.integrableOn_Icc lam x =
        pruferRho q hq_cont.continuousOn.integrableOn_Icc lam x *
          Real.sin (pruferTheta q hq_cont.continuousOn.integrableOn_Icc lam x) ∧
      slZ q hq_cont.continuousOn.integrableOn_Icc lam x =
        pruferRho q hq_cont.continuousOn.integrableOn_Icc lam x *
          Real.cos (pruferTheta q hq_cont.continuousOn.integrableOn_Icc lam x) := by
  have hq : IntegrableOn q I01 volume := hq_cont.continuousOn.integrableOn_Icc
  let θ := pruferTheta q hq lam
  let u := pruferU q hq lam
  let ρ := pruferRho q hq lam
  let yT : ℝ → ℝ := fun x => ρ x * Real.sin (θ x)
  let zT : ℝ → ℝ := fun x => ρ x * Real.cos (θ x)
  have hθ_cont : Continuous θ := pruferTheta_continuous hq lam
  have hfθ_cont : Continuous (fun t => pruferF q lam t (θ t)) := by
    dsimp only [pruferF]
    exact continuous_const.add
      (((continuous_const.sub hq_cont).sub continuous_const).mul
        ((Real.continuous_sin.comp hθ_cont).pow 2))
  have hfu_cont : Continuous (fun t => (1 + q t - lam) * Real.sin (θ t) * Real.cos (θ t)) :=
    (((continuous_const.add hq_cont).sub continuous_const).mul
      (Real.continuous_sin.comp hθ_cont)).mul (Real.continuous_cos.comp hθ_cont)
  have hu_cont : Continuous u := by
    have h1 : ∀ x, HasDerivAt u ((1 + q x - lam) * Real.sin (θ x) * Real.cos (θ x)) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hfu_cont.intervalIntegrable 0 x)
        (hfu_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hfu_cont.continuousAt
    exact continuous_iff_continuousAt.mpr fun x => (h1 x).continuousAt
  have hρ_cont : Continuous ρ := Real.continuous_exp.comp hu_cont
  have hyT_cont : Continuous yT := hρ_cont.mul (Real.continuous_sin.comp hθ_cont)
  have hzT_cont : Continuous zT := hρ_cont.mul (Real.continuous_cos.comp hθ_cont)
  -- Check derivatives of `θ`, `u`, `yT`, `zT` on `I01` (using `HasDerivWithinAt` on `I01`!)
  -- Wait: define `θ_int x := ∫ t in 0..x, pruferF q lam t (θ t)` which agrees with `θ` on `I01`
  -- and has global `HasDerivAt` everywhere!
  let θI : ℝ → ℝ := fun x => ∫ t in 0..x, pruferF q lam t (θ t)
  have hθI_eq : ∀ x ∈ I01, θI x = θ x := fun x hx => (pruferTheta_eq hq lam x hx).symm
  have hθI_deriv : ∀ x, HasDerivAt θI (pruferF q lam x (θ x)) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hfθ_cont.intervalIntegrable 0 x)
      (hfθ_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hfθ_cont.continuousAt
  have hu_deriv : ∀ x, HasDerivAt u ((1 + q x - lam) * Real.sin (θ x) * Real.cos (θ x)) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hfu_cont.intervalIntegrable 0 x)
      (hfu_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hfu_cont.continuousAt
  have hρ_deriv : ∀ x, HasDerivAt ρ (ρ x * ((1 + q x - lam) * Real.sin (θ x) * Real.cos (θ x))) x :=
    fun x => ((hu_deriv x).exp).congr_deriv (by dsimp only [ρ, pruferRho])
  let yI : ℝ → ℝ := fun x => ρ x * Real.sin (θI x)
  let zI : ℝ → ℝ := fun x => ρ x * Real.cos (θI x)
  have hyI_deriv : ∀ x ∈ I01, HasDerivAt yI (zI x) x := by
    intro x hx
    have h1 : HasDerivAt yI
        (ρ x * ((1 + q x - lam) * Real.sin (θ x) * Real.cos (θ x)) * Real.sin (θI x) +
          ρ x * (Real.cos (θI x) * pruferF q lam x (θ x))) x :=
      (hρ_deriv x).mul ((Real.hasDerivAt_sin (θI x)).comp x (hθI_deriv x))
    refine h1.congr_deriv ?_
    dsimp only [zI]
    rw [hθI_eq x hx, pruferF_eq_cos_sin]
    linear_combination ρ x * Real.cos (θ x) * Real.sin_sq_add_cos_sq (θ x)
  have hzI_deriv : ∀ x ∈ I01, HasDerivAt zI ((q x - lam) * yI x) x := by
    intro x hx
    have h1 : HasDerivAt zI
        (ρ x * ((1 + q x - lam) * Real.sin (θ x) * Real.cos (θ x)) * Real.cos (θI x) +
          ρ x * (-Real.sin (θI x) * pruferF q lam x (θ x))) x :=
      (hρ_deriv x).mul ((Real.hasDerivAt_cos (θI x)).comp x (hθI_deriv x))
    refine h1.congr_deriv ?_
    dsimp only [yI]
    rw [hθI_eq x hx, pruferF_eq_cos_sin]
    linear_combination ρ x * (q x - lam) * Real.sin (θ x) * Real.sin_sq_add_cos_sq (θ x)
  have hsol : ∀ x ∈ I01, yT x = (∫ t in 0..x, zT t) ∧ zT x = 1 + ∫ t in 0..x, (q t - lam) * yT t := by
    intro x hx
    have hsub : Set.uIcc 0 x ⊆ I01 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx
    have hy0 : yI 0 = 0 := by simp [yI, θI]
    have hz0 : zI 0 = 1 := by simp [zI, ρ, pruferRho, pruferU, θI]
    have hy_ftc : ∫ t in 0..x, zI t = yI x - yI 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hyI_deriv t (hsub ht))
        ((hρ_cont.mul (Real.continuous_cos.comp
          (continuous_iff_continuousAt.mpr fun t => (hθI_deriv t).continuousAt))).intervalIntegrable 0 x)
    have hz_ftc : ∫ t in 0..x, (q t - lam) * yI t = zI x - zI 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hzI_deriv t (hsub ht))
        (((hq_cont.sub continuous_const).mul (hρ_cont.mul (Real.continuous_sin.comp
          (continuous_iff_continuousAt.mpr fun t => (hθI_deriv t).continuousAt)))).intervalIntegrable 0 x)
    have hyI_eq : ∀ t ∈ I01, yI t = yT t := fun t ht => by simp [yI, yT, hθI_eq t ht]
    have hzI_eq : ∀ t ∈ I01, zI t = zT t := fun t ht => by simp [zI, zT, hθI_eq t ht]
    constructor
    · rw [← hyI_eq x hx]
      have hc : ∫ t in 0..x, zT t = ∫ t in 0..x, zI t :=
        intervalIntegral.integral_congr fun t ht => (hzI_eq t (hsub ht)).symm
      rw [hc, hy_ftc, hy0, sub_zero]
    · rw [← hzI_eq x hx]
      have hc : ∫ t in 0..x, (q t - lam) * yT t = ∫ t in 0..x, (q t - lam) * yI t :=
        intervalIntegral.integral_congr fun t ht => by rw [hyI_eq t (hsub ht)]
      rw [hc, hz_ftc, hz0]; ring
  have huniq := slYZ_unique hq lam hyT_cont.continuousOn hzT_cont.continuousOn hsol
  intro x hx
  exact ⟨(huniq x hx).1.symm, (huniq x hx).2.symm⟩

/-- Polar identity for EVERY integrable potential `q ∈ L¹(I01)` via `L¹` density of continuous functions. -/
lemma slYZ_eq_prufer {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    ∀ x ∈ I01,
      slY q hq lam x = pruferRho q hq lam x * Real.sin (pruferTheta q hq lam x) ∧
      slZ q hq lam x = pruferRho q hq lam x * Real.cos (pruferTheta q hq lam x) := by
  obtain ⟨Cθ, hCθ_nn, hCθ⟩ := pruferTheta_L1_stability hq lam
  obtain ⟨Cs, hCs_nn, hCs⟩ := slSol_L1_stability hq lam
  -- Sequence of continuous approximations `q_n → q` in `L¹(I01)`
  have happrox : ∀ n : ℕ, ∃ g : ℝ → ℝ, Continuous g ∧ ∫ t in I01, |q t - g t| ≤ 1 / ((n : ℝ) + 4) :=
    fun n => exists_continuous_L1_approx hq (by positivity)
  choose g hg_cont hg_err using happrox
  have hgn_int : ∀ n, IntegrableOn (g n) I01 volume := fun n =>
    (hg_cont n).continuousOn.integrableOn_Icc
  have herr_tendsto : Tendsto (fun n : ℕ => ∫ t in I01, |q t - g n t|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _)
      hg_err ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  intro x hx
  have hθ_lim : Tendsto (fun n => pruferTheta (g n) (hgn_int n) lam x) atTop
      (𝓝 (pruferTheta q hq lam x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using herr_tendsto.const_mul Cθ)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hCθ (hgn_int n) x hx
  have hu_lim : Tendsto (fun n => pruferU (g n) (hgn_int n) lam x) atTop
      (𝓝 (pruferU q hq lam x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    -- Bound `|u_n(x) - u(x)|` by `∫ |q - g_n| + (∫ |1 + q - lam|) * 2 * Cθ * ∫ |q - g_n|`
    set A : ℝ := ∫ t in I01, |1 + q t - lam|
    have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using herr_tendsto.const_mul (1 + 2 * A * Cθ))
    dsimp only [pruferU]
    have hf1 : IntegrableOn (fun t => (1 + g n t - lam) *
        Real.sin (pruferTheta (g n) (hgn_int n) lam t) *
        Real.cos (pruferTheta (g n) (hgn_int n) lam t)) I01 volume := by
      have hsc : ContinuousOn (fun t => Real.sin (pruferTheta (g n) (hgn_int n) lam t) *
          Real.cos (pruferTheta (g n) (hgn_int n) lam t)) I01 :=
        ((Real.continuous_sin.comp (pruferTheta_continuous (hgn_int n) lam)).mul
          (Real.continuous_cos.comp (pruferTheta_continuous (hgn_int n) lam))).continuousOn
      simpa [mul_assoc] using integrableOn_mul_continuousOn
        (((integrableOn_const_I01 1).add (hgn_int n)).sub (integrableOn_const_I01 lam)) hsc
    have hf2 : IntegrableOn (fun t => (1 + q t - lam) *
        Real.sin (pruferTheta q hq lam t) * Real.cos (pruferTheta q hq lam t)) I01 volume := by
      have hsc : ContinuousOn (fun t => Real.sin (pruferTheta q hq lam t) *
          Real.cos (pruferTheta q hq lam t)) I01 :=
        ((Real.continuous_sin.comp (pruferTheta_continuous hq lam)).mul
          (Real.continuous_cos.comp (pruferTheta_continuous hq lam))).continuousOn
      simpa [mul_assoc] using integrableOn_mul_continuousOn
        (((integrableOn_const_I01 1).add hq).sub (integrableOn_const_I01 lam)) hsc
    rw [← intervalIntegral.integral_sub
      (integrableOn_intervalIntegrable hf1 ⟨le_rfl, zero_le_one⟩ hx)
      (integrableOn_intervalIntegrable hf2 ⟨le_rfl, zero_le_one⟩ hx)]
    calc ‖∫ t in 0..x, ((1 + g n t - lam) * Real.sin (pruferTheta (g n) (hgn_int n) lam t) *
            Real.cos (pruferTheta (g n) (hgn_int n) lam t) -
            (1 + q t - lam) * Real.sin (pruferTheta q hq lam t) *
            Real.cos (pruferTheta q hq lam t))‖
        ≤ ∫ t in 0..x, ‖(1 + g n t - lam) * Real.sin (pruferTheta (g n) (hgn_int n) lam t) *
            Real.cos (pruferTheta (g n) (hgn_int n) lam t) -
            (1 + q t - lam) * Real.sin (pruferTheta q hq lam t) *
            Real.cos (pruferTheta q hq lam t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.1
      _ ≤ ∫ t in I01, ‖(1 + g n t - lam) * Real.sin (pruferTheta (g n) (hgn_int n) lam t) *
            Real.cos (pruferTheta (g n) (hgn_int n) lam t) -
            (1 + q t - lam) * Real.sin (pruferTheta q hq lam t) *
            Real.cos (pruferTheta q hq lam t)‖ := by
          rw [intervalIntegral.integral_of_le hx.1]
          exact setIntegral_mono_set (hf1.sub hf2).norm (ae_of_all _ fun _ => norm_nonneg _)
            (Eventually.of_forall fun t ht => ⟨ht.1.le, le_trans ht.2 hx.2⟩)
      _ ≤ ∫ t in I01, (|q t - g n t| +
            |1 + q t - lam| * (2 * (Cθ * ∫ s in I01, |q s - g n s|))) := by
          have hqgn : IntegrableOn (fun t => |q t - g n t|) I01 volume := (hq.sub (hgn_int n)).abs
          have h1q : IntegrableOn (fun t => |1 + q t - lam|) I01 volume :=
            (((integrableOn_const_I01 1).add hq).sub (integrableOn_const_I01 lam)).abs
          refine setIntegral_mono_on (hf1.sub hf2).norm
            (hqgn.add (h1q.mul_const _))
            measurableSet_Icc fun t ht => ?_
          set a₁ := pruferTheta (g n) (hgn_int n) lam t
          set a₂ := pruferTheta q hq lam t
          have hsc_diff : |Real.sin a₁ * Real.cos a₁ - Real.sin a₂ * Real.cos a₂| ≤ 2 * |a₁ - a₂| := by
            have h1 : Real.sin a₁ * Real.cos a₁ - Real.sin a₂ * Real.cos a₂ =
                (Real.sin a₁ - Real.sin a₂) * Real.cos a₁ +
                Real.sin a₂ * (Real.cos a₁ - Real.cos a₂) := by ring
            rw [h1]
            have hls : |Real.sin a₁ - Real.sin a₂| ≤ |a₁ - a₂| := abs_sin_sub_sin_le a₁ a₂
            have hlc : |Real.cos a₁ - Real.cos a₂| ≤ |a₁ - a₂| := abs_cos_sub_cos_le a₁ a₂
            calc |(Real.sin a₁ - Real.sin a₂) * Real.cos a₁ +
                    Real.sin a₂ * (Real.cos a₁ - Real.cos a₂)|
                ≤ |(Real.sin a₁ - Real.sin a₂) * Real.cos a₁| +
                  |Real.sin a₂ * (Real.cos a₁ - Real.cos a₂)| := abs_add_le _ _
              _ = |Real.sin a₁ - Real.sin a₂| * |Real.cos a₁| +
                  |Real.sin a₂| * |Real.cos a₁ - Real.cos a₂| := by rw [abs_mul, abs_mul]
              _ ≤ |a₁ - a₂| * 1 + 1 * |a₁ - a₂| := add_le_add
                  (mul_le_mul hls (Real.abs_cos_le_one _) (abs_nonneg _) (abs_nonneg _))
                  (mul_le_mul (Real.abs_sin_le_one _) hlc (abs_nonneg _) zero_le_one)
              _ = 2 * |a₁ - a₂| := by ring
          have hsc_bd : |Real.sin a₁ * Real.cos a₁| ≤ 1 := by
            rw [abs_mul]
            exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
          have hsplit : (1 + g n t - lam) * Real.sin a₁ * Real.cos a₁ -
              (1 + q t - lam) * Real.sin a₂ * Real.cos a₂ =
              -(q t - g n t) * (Real.sin a₁ * Real.cos a₁) +
              (1 + q t - lam) * (Real.sin a₁ * Real.cos a₁ - Real.sin a₂ * Real.cos a₂) := by ring
          rw [Real.norm_eq_abs, hsplit]
          calc |-(q t - g n t) * (Real.sin a₁ * Real.cos a₁) +
                  (1 + q t - lam) * (Real.sin a₁ * Real.cos a₁ - Real.sin a₂ * Real.cos a₂)|
              ≤ |-(q t - g n t) * (Real.sin a₁ * Real.cos a₁)| +
                |(1 + q t - lam) * (Real.sin a₁ * Real.cos a₁ - Real.sin a₂ * Real.cos a₂)| :=
                abs_add_le _ _
            _ = |q t - g n t| * |Real.sin a₁ * Real.cos a₁| +
                |1 + q t - lam| * |Real.sin a₁ * Real.cos a₁ - Real.sin a₂ * Real.cos a₂| := by
                rw [abs_mul (-(q t - g n t)), abs_neg, abs_mul (1 + q t - lam)]
            _ ≤ |q t - g n t| * 1 + |1 + q t - lam| * (2 * |a₁ - a₂|) := add_le_add
                (mul_le_mul_of_nonneg_left hsc_bd (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hsc_diff (abs_nonneg _))
            _ ≤ |q t - g n t| + |1 + q t - lam| * (2 * (Cθ * ∫ s in I01, |q s - g n s|)) := by
                have ha_le : |a₁ - a₂| ≤ Cθ * ∫ s in I01, |q s - g n s| := by
                  rw [abs_sub_comm]; exact hCθ (hgn_int n) t ht
                nlinarith [abs_nonneg (1 + q t - lam)]
      _ = (1 + 2 * A * Cθ) * ∫ t in I01, |q t - g n t| := by
          have hqgn : IntegrableOn (fun t => |q t - g n t|) I01 volume := (hq.sub (hgn_int n)).abs
          have h1q : IntegrableOn (fun t => |1 + q t - lam|) I01 volume :=
            (((integrableOn_const_I01 1).add hq).sub (integrableOn_const_I01 lam)).abs
          rw [integral_add hqgn (h1q.mul_const _), integral_mul_const]
          dsimp only [A]; ring
  have hsl_lim : Tendsto (fun n => slSol (g n) (hgn_int n) lam x) atTop (𝓝 (slSol q hq lam x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using herr_tendsto.const_mul Cs)
    have hq4 : ∫ t in I01, |q t - g n t| ≤ 1 / 4 := by
      refine (hg_err n).trans ?_
      have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_div_le_one_div_of_le (by norm_num) h4
    exact hCs (hgn_int n) hq4 x hx
  have hy_lim : Tendsto (fun n => slY (g n) (hgn_int n) lam x) atTop (𝓝 (slY q hq lam x)) :=
    (continuous_fst.tendsto _).comp hsl_lim
  have hz_lim : Tendsto (fun n => slZ (g n) (hgn_int n) lam x) atTop (𝓝 (slZ q hq lam x)) :=
    (continuous_snd.tendsto _).comp hsl_lim
  have hρ_lim : Tendsto (fun n => pruferRho (g n) (hgn_int n) lam x) atTop
      (𝓝 (pruferRho q hq lam x)) := (Real.continuous_exp.tendsto _).comp hu_lim
  have hy_lim2 : Tendsto (fun n => slY (g n) (hgn_int n) lam x) atTop
      (𝓝 (pruferRho q hq lam x * Real.sin (pruferTheta q hq lam x))) := by
    have heq : (fun n => slY (g n) (hgn_int n) lam x) =
        (fun n => pruferRho (g n) (hgn_int n) lam x * Real.sin (pruferTheta (g n) (hgn_int n) lam x)) := by
      ext n; exact (slYZ_eq_prufer_of_continuous (hg_cont n) lam x hx).1
    rw [heq]
    exact hρ_lim.mul ((Real.continuous_sin.tendsto _).comp hθ_lim)
  have hz_lim2 : Tendsto (fun n => slZ (g n) (hgn_int n) lam x) atTop
      (𝓝 (pruferRho q hq lam x * Real.cos (pruferTheta q hq lam x))) := by
    have heq : (fun n => slZ (g n) (hgn_int n) lam x) =
        (fun n => pruferRho (g n) (hgn_int n) lam x * Real.cos (pruferTheta (g n) (hgn_int n) lam x)) := by
      ext n; exact (slYZ_eq_prufer_of_continuous (hg_cont n) lam x hx).2
    rw [heq]
    exact hρ_lim.mul ((Real.continuous_cos.tendsto _).comp hθ_lim)
  exact ⟨tendsto_nhds_unique hy_lim hy_lim2, tendsto_nhds_unique hz_lim hz_lim2⟩

lemma pruferTheta_comparison_of_continuous {q : ℝ → ℝ} (hq_cont : Continuous q)
    {lam μ : ℝ} (hlam : lam < μ) :
    Real.exp (∫ t in I01, pruferL q lam t) *
      (pruferTheta q hq_cont.continuousOn.integrableOn_Icc μ 1 -
       pruferTheta q hq_cont.continuousOn.integrableOn_Icc lam 1) ≥
      (μ - lam) * ∫ t in I01,
        (Real.sin (pruferTheta q hq_cont.continuousOn.integrableOn_Icc μ t)) ^ 2 := by
  have hq : IntegrableOn q I01 volume := hq_cont.continuousOn.integrableOn_Icc
  let θ₁ := pruferTheta q hq lam
  let θ₂ := pruferTheta q hq μ
  let L := pruferL q lam
  have hL_cont : Continuous L := by
    dsimp only [L, pruferL]
    exact continuous_const.mul (continuous_const.add (continuous_const.sub hq_cont).abs)
  have hf1_cont : Continuous (fun t => pruferF q lam t (θ₁ t)) :=
    continuous_const.add (((continuous_const.sub hq_cont).sub continuous_const).mul
      ((Real.continuous_sin.comp (pruferTheta_continuous hq lam)).pow 2))
  have hf2_cont : Continuous (fun t => pruferF q μ t (θ₂ t)) :=
    continuous_const.add (((continuous_const.sub hq_cont).sub continuous_const).mul
      ((Real.continuous_sin.comp (pruferTheta_continuous hq μ)).pow 2))
  let θ₁I : ℝ → ℝ := fun x => ∫ t in 0..x, pruferF q lam t (θ₁ t)
  let θ₂I : ℝ → ℝ := fun x => ∫ t in 0..x, pruferF q μ t (θ₂ t)
  let w : ℝ → ℝ := fun x => θ₂I x - θ₁I x
  have hw_eq : ∀ x ∈ I01, w x = θ₂ x - θ₁ x := fun x hx => by
    dsimp only [w, θ₁I, θ₂I]
    rw [← pruferTheta_eq hq lam x hx, ← pruferTheta_eq hq μ x hx]
  have hw0 : w 0 = 0 := by simp [w, θ₁I, θ₂I]
  have hw_deriv : ∀ x, HasDerivAt w (pruferF q μ x (θ₂ x) - pruferF q lam x (θ₁ x)) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hf2_cont.intervalIntegrable 0 x)
      (hf2_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf2_cont.continuousAt).sub
    (intervalIntegral.integral_hasDerivAt_right (hf1_cont.intervalIntegrable 0 x)
      (hf1_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf1_cont.continuousAt)
  have hw_cont : Continuous w :=
    continuous_iff_continuousAt.mpr fun x => (hw_deriv x).continuousAt
  let A : ℝ → ℝ := fun x => ∫ t in 0..x, L t
  have hA_deriv : ∀ x, HasDerivAt A (L x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hL_cont.intervalIntegrable 0 x)
      (hL_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hL_cont.continuousAt
  -- Step 1: prove `0 ≤ w x` for all `x ∈ I01`.
  have hw_nn : ∀ x ∈ I01, 0 ≤ w x := by
    intro x₁ hx₁
    by_contra hlt
    push Not at hlt
    let S : Set ℝ := {x ∈ Set.Icc 0 x₁ | 0 ≤ w x}
    have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, hx₁.1⟩, by rw [hw0]⟩⟩
    have hS_bdd : BddAbove S := ⟨x₁, fun x hx => hx.1.2⟩
    let x₀ : ℝ := sSup S
    have hx₀_ge0 : 0 ≤ x₀ := le_csSup hS_bdd ⟨⟨le_rfl, hx₁.1⟩, by rw [hw0]⟩
    have hx₀_le1 : x₀ ≤ x₁ := csSup_le hS_ne fun x hx => hx.1.2
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hw_cont)
    have hx₀_mem : x₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hx₀_lt : x₀ < x₁ := lt_of_le_of_ne hx₀_le1 fun heq => by linarith [hx₀_mem.2, heq ▸ hlt]
    have hw_neg_on : ∀ t ∈ Set.Ioo x₀ x₁, w t < 0 := by
      intro t ht
      by_contra hge
      push Not at hge
      have ht_mem : t ∈ S := ⟨⟨le_trans hx₀_ge0 ht.1.le, ht.2.le⟩, hge⟩
      linarith [le_csSup hS_bdd ht_mem, ht.1]
    have hw_x₀ : w x₀ = 0 := by
      refine le_antisymm ?_ hx₀_mem.2
      have hseq : Tendsto (fun n : ℕ => x₀ + (x₁ - x₀) / ((n : ℝ) + 2)) atTop (𝓝 x₀) := by
        have hdiv : Tendsto (fun n : ℕ => (x₁ - x₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add hdiv
      have hw_tend : Tendsto (fun n : ℕ => w (x₀ + (x₁ - x₀) / ((n : ℝ) + 2))) atTop (𝓝 (w x₀)) :=
        (hw_cont.tendsto x₀).comp hseq
      refine le_of_tendsto hw_tend (Eventually.of_forall fun n => ?_)
      have hpos : 0 < (x₁ - x₀) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
      have hlt' : (x₁ - x₀) / ((n : ℝ) + 2) < x₁ - x₀ := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact (hw_neg_on _ ⟨by linarith, by linarith⟩).le
    have hw_le0 : ∀ t ∈ Set.Icc x₀ x₁, w t ≤ 0 := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact hw_x₀.le
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt'
        · exact hlt.le
        · exact (hw_neg_on t ⟨hgt, hlt'⟩).le
    -- `g t = exp(-A t) * w t` has `g' ≥ 0` on `[x₀, x₁]`
    let g : ℝ → ℝ := fun t => Real.exp (-A t) * w t
    have hg_deriv : ∀ t ∈ Set.Icc x₀ x₁,
        HasDerivAt g (Real.exp (-A t) * ((pruferF q μ t (θ₂ t) - pruferF q lam t (θ₁ t)) - L t * w t)) t := by
      intro t _
      have h1 : HasDerivAt g
          (Real.exp (-A t) * -L t * w t +
            Real.exp (-A t) * (pruferF q μ t (θ₂ t) - pruferF q lam t (θ₁ t))) t :=
        ((hA_deriv t).neg.exp).mul (hw_deriv t)
      exact h1.congr_deriv (by ring)
    have hg_deriv_nn : ∀ t ∈ Set.Icc x₀ x₁,
        0 ≤ Real.exp (-A t) * ((pruferF q μ t (θ₂ t) - pruferF q lam t (θ₁ t)) - L t * w t) := by
      intro t ht
      refine mul_nonneg (Real.exp_pos _).le ?_
      have ht_unit : t ∈ I01 := ⟨le_trans hx₀_ge0 ht.1, le_trans ht.2 hx₁.2⟩
      have hdiff : pruferF q μ t (θ₂ t) - pruferF q lam t (θ₁ t) =
          (pruferF q lam t (θ₂ t) - pruferF q lam t (θ₁ t)) + (μ - lam) * Real.sin (θ₂ t) ^ 2 := by
        dsimp only [pruferF]; ring
      have hlip : |pruferF q lam t (θ₂ t) - pruferF q lam t (θ₁ t)| ≤ L t * |θ₂ t - θ₁ t| := by
        simpa [Real.norm_eq_abs, L] using pruferF_lip q lam t (θ₂ t) (θ₁ t)
      have hwt : θ₂ t - θ₁ t = w t := (hw_eq t ht_unit).symm
      rw [hwt, abs_of_nonpos (hw_le0 t ht)] at hlip
      have h1 : -(L t * -w t) ≤ pruferF q lam t (θ₂ t) - pruferF q lam t (θ₁ t) :=
        (abs_le.mp hlip).1
      have h2 : 0 ≤ (μ - lam) * Real.sin (θ₂ t) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hg_mono : g x₀ ≤ g x₁ := by
      have hg_int : IntervalIntegrable
          (fun t => Real.exp (-A t) * ((pruferF q μ t (θ₂ t) - pruferF q lam t (θ₁ t)) - L t * w t))
          volume x₀ x₁ := by
        have hcont : Continuous (fun t =>
            Real.exp (-A t) * ((pruferF q μ t (θ₂ t) - pruferF q lam t (θ₁ t)) - L t * w t)) :=
          (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun t => (hA_deriv t).neg.continuousAt)).mul
            ((hf2_cont.sub hf1_cont).sub (hL_cont.mul hw_cont))
        exact hcont.intervalIntegrable x₀ x₁
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hg_deriv t (by rwa [Set.uIcc_of_le hx₀_lt.le] at ht)) hg_int
      have hnn := intervalIntegral.integral_nonneg (μ := volume) hx₀_lt.le hg_deriv_nn
      linarith
    have hg0 : g x₀ = 0 := by simp [g, hw_x₀]
    have hg1 : g x₁ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hlt
    linarith
  -- Step 2: since `0 ≤ w x` on `I01`, `(exp(A x) * w x)' ≥ (μ - lam) * sin(θ₂ x)^2`.
  let G : ℝ → ℝ := fun t => Real.exp (A t) * w t
  have hG_deriv : ∀ t ∈ I01,
      HasDerivAt G (Real.exp (A t) * ((pruferF q μ t (θ₂ t) - pruferF q lam t (θ₁ t)) + L t * w t)) t := by
    intro t _
    have h1 : HasDerivAt G
        (Real.exp (A t) * L t * w t +
          Real.exp (A t) * (pruferF q μ t (θ₂ t) - pruferF q lam t (θ₁ t))) t :=
      ((hA_deriv t).exp).mul (hw_deriv t)
    exact h1.congr_deriv (by ring)
  have hG_cont_d : Continuous (fun t =>
      Real.exp (A t) * ((pruferF q μ t (θ₂ t) - pruferF q lam t (θ₁ t)) + L t * w t)) :=
    (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun t => (hA_deriv t).continuousAt)).mul
      ((hf2_cont.sub hf1_cont).add (hL_cont.mul hw_cont))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hG_deriv t (by simpa [I01, Set.uIcc_of_le (zero_le_one' ℝ)] using ht))
    (hG_cont_d.intervalIntegrable 0 1)
  have hmono : ∫ t in (0 : ℝ)..1, (μ - lam) * Real.sin (θ₂ t) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, Real.exp (A t) * ((pruferF q μ t (θ₂ t) - pruferF q lam t (θ₁ t)) + L t * w t) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.mul ((Real.continuous_sin.comp (pruferTheta_continuous hq μ)).pow 2)).intervalIntegrable 0 1)
      (hG_cont_d.intervalIntegrable 0 1) fun t ht => ?_
    have ht_unit : t ∈ I01 := ht
    have hdiff : pruferF q μ t (θ₂ t) - pruferF q lam t (θ₁ t) =
        (pruferF q lam t (θ₂ t) - pruferF q lam t (θ₁ t)) + (μ - lam) * Real.sin (θ₂ t) ^ 2 := by
      dsimp only [pruferF]; ring
    have hlip : |pruferF q lam t (θ₂ t) - pruferF q lam t (θ₁ t)| ≤ L t * |θ₂ t - θ₁ t| := by
      simpa [Real.norm_eq_abs, L] using pruferF_lip q lam t (θ₂ t) (θ₁ t)
    have hwt : θ₂ t - θ₁ t = w t := (hw_eq t ht_unit).symm
    rw [hwt, abs_of_nonneg (hw_nn t ht_unit)] at hlip
    have h1 : -(L t * w t) ≤ pruferF q lam t (θ₂ t) - pruferF q lam t (θ₁ t) := (abs_le.mp hlip).1
    have hA_nn : 0 ≤ A t := intervalIntegral.integral_nonneg ht.1 fun s _ => pruferL_nonneg q lam s
    have hexp_ge : 1 ≤ Real.exp (A t) := Real.one_le_exp hA_nn
    have hsin_nn : 0 ≤ (μ - lam) * Real.sin (θ₂ t) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  rw [hftc, show G 0 = 0 by simp [G, hw0], sub_zero] at hmono
  have hG1 : G 1 = Real.exp (∫ t in I01, pruferL q lam t) * (θ₂ 1 - θ₁ 1) := by
    dsimp only [G, A, L]
    rw [hw_eq 1 ⟨zero_le_one, le_rfl⟩, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
  have hRHS : ∫ t in (0 : ℝ)..1, (μ - lam) * Real.sin (θ₂ t) ^ 2 =
      (μ - lam) * ∫ t in I01, Real.sin (θ₂ t) ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
  linarith

lemma pruferTheta_strictMono {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) :
    StrictMono (fun lam => pruferTheta q hq lam 1) := by
  intro lam μ hlam
  obtain ⟨C₁, _, hC₁⟩ := pruferTheta_L1_stability hq lam
  obtain ⟨C₂, _, hC₂⟩ := pruferTheta_L1_stability hq μ
  have happrox : ∀ n : ℕ, ∃ g : ℝ → ℝ, Continuous g ∧ ∫ t in I01, |q t - g t| ≤ 1 / ((n : ℝ) + 1) :=
    fun n => exists_continuous_L1_approx hq (by positivity)
  choose g hg_cont hg_err using happrox
  have hgn_int : ∀ n, IntegrableOn (g n) I01 volume := fun n =>
    (hg_cont n).continuousOn.integrableOn_Icc
  have herr_tendsto : Tendsto (fun n : ℕ => ∫ t in I01, |q t - g n t|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _)
      hg_err ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Limits of LHS and RHS of `pruferTheta_comparison_of_continuous`
  have hL_lim : Tendsto (fun n => ∫ t in I01, pruferL (g n) lam t) atTop
      (𝓝 (∫ t in I01, pruferL q lam t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using herr_tendsto.const_mul 2)
    rw [← integral_sub (pruferL_integrableOn (hgn_int n) lam) (pruferL_integrableOn hq lam)]
    calc ‖∫ t in I01, (pruferL (g n) lam t - pruferL q lam t)‖
        ≤ ∫ t in I01, ‖pruferL (g n) lam t - pruferL q lam t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in I01, 2 * |q t - g n t| := by
          refine setIntegral_mono_on
            ((pruferL_integrableOn (hgn_int n) lam).sub (pruferL_integrableOn hq lam)).norm
            ((hq.sub (hgn_int n)).abs.const_mul 2) measurableSet_Icc fun t _ => ?_
          rw [Real.norm_eq_abs]; dsimp only [pruferL]
          have h1 : 2 * (1 + |lam - g n t|) - 2 * (1 + |lam - q t|) =
              2 * (|lam - g n t| - |lam - q t|) := by ring
          rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have h2 : abs (|lam - g n t| - |lam - q t|) ≤ |(lam - g n t) - (lam - q t)| :=
            abs_abs_sub_abs_le_abs_sub _ _
          have h3 : (lam - g n t) - (lam - q t) = q t - g n t := by ring
          rw [h3] at h2; linarith
      _ = 2 * ∫ t in I01, |q t - g n t| := integral_const_mul _ _
  have hθ₁_lim : Tendsto (fun n => pruferTheta (g n) (hgn_int n) lam 1) atTop
      (𝓝 (pruferTheta q hq lam 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using herr_tendsto.const_mul C₁)
    rw [Real.norm_eq_abs, abs_sub_comm]; exact hC₁ (hgn_int n) 1 ⟨zero_le_one, le_rfl⟩
  have hθ₂_lim : Tendsto (fun n => pruferTheta (g n) (hgn_int n) μ 1) atTop
      (𝓝 (pruferTheta q hq μ 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using herr_tendsto.const_mul C₂)
    rw [Real.norm_eq_abs, abs_sub_comm]; exact hC₂ (hgn_int n) 1 ⟨zero_le_one, le_rfl⟩
  have hsin_lim : Tendsto
      (fun n => ∫ t in I01, (Real.sin (pruferTheta (g n) (hgn_int n) μ t)) ^ 2) atTop
      (𝓝 (∫ t in I01, (Real.sin (pruferTheta q hq μ t)) ^ 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using herr_tendsto.const_mul (2 * C₂))
    have hi1 : IntegrableOn (fun t => Real.sin (pruferTheta (g n) (hgn_int n) μ t) ^ 2) I01 volume :=
      ((Real.continuous_sin.comp (pruferTheta_continuous (hgn_int n) μ)).pow 2).continuousOn.integrableOn_Icc
    have hi2 : IntegrableOn (fun t => Real.sin (pruferTheta q hq μ t) ^ 2) I01 volume :=
      ((Real.continuous_sin.comp (pruferTheta_continuous hq μ)).pow 2).continuousOn.integrableOn_Icc
    rw [← integral_sub hi1 hi2]
    calc ‖∫ t in I01, (Real.sin (pruferTheta (g n) (hgn_int n) μ t) ^ 2 -
            Real.sin (pruferTheta q hq μ t) ^ 2)‖
        ≤ ∫ t in I01, ‖Real.sin (pruferTheta (g n) (hgn_int n) μ t) ^ 2 -
            Real.sin (pruferTheta q hq μ t) ^ 2‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _t in I01, 2 * C₂ * ∫ s in I01, |q s - g n s| := by
          refine setIntegral_mono_on (hi1.sub hi2).norm (integrableOn_const_I01 _) measurableSet_Icc fun t ht => ?_
          rw [Real.norm_eq_abs]
          calc |Real.sin (pruferTheta (g n) (hgn_int n) μ t) ^ 2 - Real.sin (pruferTheta q hq μ t) ^ 2|
              ≤ 2 * |pruferTheta (g n) (hgn_int n) μ t - pruferTheta q hq μ t| :=
                abs_sin_sq_sub_sin_sq_le _ _
            _ ≤ 2 * (C₂ * ∫ s in I01, |q s - g n s|) := by
                rw [abs_sub_comm]; linarith [hC₂ (hgn_int n) t ht]
            _ = 2 * C₂ * ∫ s in I01, |q s - g n s| := by ring
      _ = 2 * C₂ * ∫ s in I01, |q s - g n s| := by simp [I01]
  have hineq : (μ - lam) * ∫ t in I01, (Real.sin (pruferTheta q hq μ t)) ^ 2 ≤
      Real.exp (∫ t in I01, pruferL q lam t) *
        (pruferTheta q hq μ 1 - pruferTheta q hq lam 1) :=
    le_of_tendsto_of_tendsto (hsin_lim.const_mul (μ - lam))
      (((Real.continuous_exp.tendsto _).comp hL_lim).mul (hθ₂_lim.sub hθ₁_lim))
      (Eventually.of_forall fun n => pruferTheta_comparison_of_continuous (hg_cont n) hlam)
  -- Show `∫ t in I01, sin(θ_μ t)^2 > 0`
  have hsin_pos : 0 < ∫ t in I01, (Real.sin (pruferTheta q hq μ t)) ^ 2 := by
    have hcont_s : Continuous (fun t => (Real.sin (pruferTheta q hq μ t)) ^ 2) :=
      (Real.continuous_sin.comp (pruferTheta_continuous hq μ)).pow 2
    -- There exists `t₀ ∈ Ioo 0 1` with `sin(θ_μ t₀) ≠ 0`, else `slY q hq μ ≡ 0` on `I01`, contradiction!
    have hex : ∃ t₀ ∈ Set.Ioo (0 : ℝ) 1, 0 < (Real.sin (pruferTheta q hq μ t₀)) ^ 2 := by
      by_contra hall
      push Not at hall
      have hsin0 : ∀ t ∈ I01, Real.sin (pruferTheta q hq μ t) = 0 := by
        intro t ht
        have hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Real.sin (pruferTheta q hq μ s) = 0 := fun s hs =>
          sq_eq_zero_iff.mp (le_antisymm (hall s hs) (sq_nonneg _))
        have hcl : t ∈ closure (Set.Ioo (0 : ℝ) 1) := by
          simpa [closure_Ioo (zero_ne_one' ℝ)] using ht
        exact isClosed_eq (Real.continuous_sin.comp (pruferTheta_continuous hq μ)) continuous_const
          |>.closure_subset_iff.mpr hIoo hcl
      have hy0 : ∀ t ∈ I01, slY q hq μ t = 0 := fun t ht => by
        rw [(slYZ_eq_prufer hq μ t ht).1, hsin0 t ht, mul_zero]
      have hz1 : ∀ t ∈ I01, slZ q hq μ t = 1 := fun t ht => by
        rw [(slYZ_eq hq μ t ht).2]
        have hc : ∫ s in 0..t, (q s - μ) * slY q hq μ s = 0 := by
          have heq : ∫ s in 0..t, (q s - μ) * slY q hq μ s = ∫ _s in 0..t, (0 : ℝ) :=
            intervalIntegral.integral_congr fun s hs => by
              rw [Set.uIcc_of_le ht.1] at hs
              rw [hy0 s ⟨hs.1, le_trans hs.2 ht.2⟩, mul_zero]
          rw [heq]; simp
        linarith
      have hy1 := (slYZ_eq hq μ 1 ⟨zero_le_one, le_rfl⟩).1
      have h10 : slY q hq μ 1 = 0 := hy0 1 ⟨zero_le_one, le_rfl⟩
      have h11 : ∫ s in (0 : ℝ)..1, slZ q hq μ s = 1 := by
        have heq : ∫ s in (0 : ℝ)..1, slZ q hq μ s = ∫ _s in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_congr fun s hs => by
            rw [Set.uIcc_of_le zero_le_one] at hs; exact hz1 s hs
        rw [heq]; simp
      linarith
    obtain ⟨t₀, ht₀, hpos⟩ := hex
    have hcont_at := Metric.continuousAt_iff.mp (hcont_s.continuousAt (x := t₀))
      (Real.sin (pruferTheta q hq μ t₀) ^ 2 / 2) (half_pos hpos)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont_at
    set δ : ℝ := min (min t₀ (1 - t₀)) (δ₀ / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min ht₀.1 (by linarith [ht₀.2])) (half_pos hδ₀_pos)
    have hsub : Set.Icc (t₀ - δ) (t₀ + δ) ⊆ I01 := fun t ht => by
      have h1 : δ ≤ t₀ := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : δ ≤ 1 - t₀ := le_trans (min_le_left _ _) (min_le_right _ _)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hge_half : ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ),
        Real.sin (pruferTheta q hq μ t₀) ^ 2 / 2 ≤ Real.sin (pruferTheta q hq μ t) ^ 2 := by
      intro t ht
      have hd : dist t t₀ < δ₀ := by
        rw [Real.dist_eq, abs_lt]
        have h3 : δ ≤ δ₀ / 2 := min_le_right _ _
        constructor <;> linarith [ht.1, ht.2]
      have hres := hδ₀ hd
      rw [Real.dist_eq, abs_lt] at hres
      linarith
    have hlb : 0 < (Real.sin (pruferTheta q hq μ t₀) ^ 2 / 2) * (2 * δ) := by positivity
    have hstep1 : (Real.sin (pruferTheta q hq μ t₀) ^ 2 / 2) * (2 * δ) =
        ∫ _t in Set.Icc (t₀ - δ) (t₀ + δ), (Real.sin (pruferTheta q hq μ t₀) ^ 2 / 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    have hstep2 : ∫ _t in Set.Icc (t₀ - δ) (t₀ + δ), (Real.sin (pruferTheta q hq μ t₀) ^ 2 / 2) ≤
        ∫ t in Set.Icc (t₀ - δ) (t₀ + δ), Real.sin (pruferTheta q hq μ t) ^ 2 :=
      setIntegral_mono_on (continuousOn_const.integrableOn_Icc)
        (hcont_s.continuousOn.integrableOn_Icc) measurableSet_Icc hge_half
    have hstep3 : ∫ t in Set.Icc (t₀ - δ) (t₀ + δ), Real.sin (pruferTheta q hq μ t) ^ 2 ≤
        ∫ t in I01, Real.sin (pruferTheta q hq μ t) ^ 2 :=
      setIntegral_mono_set hcont_s.continuousOn.integrableOn_Icc
        (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hsub)
    linarith
  have hprod_pos : 0 < Real.exp (∫ t in I01, pruferL q lam t) *
      (pruferTheta q hq μ 1 - pruferTheta q hq lam 1) :=
    lt_of_lt_of_le (mul_pos (by linarith) hsin_pos) hineq
  have hsub_pos : 0 < pruferTheta q hq μ 1 - pruferTheta q hq lam 1 :=
    pos_of_mul_pos_right hprod_pos (Real.exp_pos _).le
  linarith

lemma pruferTheta_nonneg_of_continuous {q : ℝ → ℝ} (hq_cont : Continuous q) (lam : ℝ) :
    ∀ x ∈ I01, 0 ≤ pruferTheta q hq_cont.continuousOn.integrableOn_Icc lam x := by
  have hq : IntegrableOn q I01 volume := hq_cont.continuousOn.integrableOn_Icc
  let θ := pruferTheta q hq lam
  have hf_cont : Continuous (fun t => pruferF q lam t (θ t)) :=
    continuous_const.add (((continuous_const.sub hq_cont).sub continuous_const).mul
      ((Real.continuous_sin.comp (pruferTheta_continuous hq lam)).pow 2))
  let θI : ℝ → ℝ := fun x => ∫ t in 0..x, pruferF q lam t (θ t)
  have hθI_eq : ∀ x ∈ I01, θI x = θ x := fun x hx => (pruferTheta_eq hq lam x hx).symm
  have hθI_deriv : ∀ x, HasDerivAt θI (pruferF q lam x (θ x)) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt
  have hθI_cont : Continuous θI := continuous_iff_continuousAt.mpr fun x => (hθI_deriv x).continuousAt
  intro x₁ hx₁
  change 0 ≤ θ x₁
  rw [← hθI_eq x₁ hx₁]
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := {x ∈ Set.Icc 0 x₁ | 0 ≤ θI x}
  have hθI0 : θI 0 = 0 := by simp [θI]
  have hS_ne : S.Nonempty := ⟨0, ⟨⟨le_rfl, hx₁.1⟩, by rw [hθI0]⟩⟩
  have hS_bdd : BddAbove S := ⟨x₁, fun x hx => hx.1.2⟩
  let x₀ : ℝ := sSup S
  have hx₀_ge0 : 0 ≤ x₀ := le_csSup hS_bdd ⟨⟨le_rfl, hx₁.1⟩, by rw [hθI0]⟩
  have hx₀_le1 : x₀ ≤ x₁ := csSup_le hS_ne fun x hx => hx.1.2
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hθI_cont)
  have hx₀_mem : x₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hx₀_lt : x₀ < x₁ := lt_of_le_of_ne hx₀_le1 fun heq => by linarith [hx₀_mem.2, heq ▸ hlt]
  have hneg_on : ∀ t ∈ Set.Ioo x₀ x₁, θI t < 0 := by
    intro t ht
    by_contra hge
    push Not at hge
    linarith [le_csSup hS_bdd (show t ∈ S from ⟨⟨le_trans hx₀_ge0 ht.1.le, ht.2.le⟩, hge⟩), ht.1]
  have hθI_x₀ : θI x₀ = 0 := by
    refine le_antisymm ?_ hx₀_mem.2
    have hseq : Tendsto (fun n : ℕ => x₀ + (x₁ - x₀) / ((n : ℝ) + 2)) atTop (𝓝 x₀) := by
      have hdiv : Tendsto (fun n : ℕ => (x₁ - x₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hdiv
    refine le_of_tendsto ((hθI_cont.tendsto x₀).comp hseq) (Eventually.of_forall fun n => ?_)
    have hpos : 0 < (x₁ - x₀) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
    have hlt' : (x₁ - x₀) / ((n : ℝ) + 2) < x₁ - x₀ := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact (hneg_on _ ⟨by linarith, by linarith⟩).le
  have hθ_x₀ : θ x₀ = 0 := by rw [← hθI_eq x₀ ⟨hx₀_ge0, le_trans hx₀_le1 hx₁.2⟩, hθI_x₀]
  have hd : HasDerivAt θI 1 x₀ := by
    have h := hθI_deriv x₀
    simpa [pruferF, hθ_x₀] using h
  -- Slope `(θI t - θI x₀) / (t - x₀) → 1`, so for `t` close to `x₀` (`t > x₀`), `θI t > 0`!
  have hsl : Tendsto (fun t => (θI t - θI x₀) / (t - x₀)) (𝓝[>] x₀) (𝓝 1) := by
    have h1 : Tendsto (slope θI x₀) (𝓝[>] x₀) (𝓝 1) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono x₀ fun t (ht : x₀ < t) => ne_of_gt ht)
    exact h1.congr fun t => slope_def_field θI x₀ t
  have hev : ∀ᶠ t in 𝓝[>] x₀, 0 < (θI t - θI x₀) / (t - x₀) :=
    hsl.eventually (Ioi_mem_nhds zero_lt_one)
  have hev2 : ∀ᶠ t in 𝓝[>] x₀, t ∈ Set.Ioo x₀ x₁ :=
    Ioo_mem_nhdsGT hx₀_lt
  obtain ⟨t, ht_pos, ht_mem⟩ := (hev.and hev2).exists
  rw [hθI_x₀, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr ht_mem.1)] at ht_pos
  linarith [hneg_on t ht_mem]

lemma pruferTheta_one_pos {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    0 < pruferTheta q hq lam 1 := by
  have hge0 : ∀ μ : ℝ, 0 ≤ pruferTheta q hq μ 1 := by
    intro μ
    obtain ⟨C, _, hC⟩ := pruferTheta_L1_stability hq μ
    have happrox : ∀ n : ℕ, ∃ g : ℝ → ℝ, Continuous g ∧ ∫ t in I01, |q t - g t| ≤ 1 / ((n : ℝ) + 1) :=
      fun n => exists_continuous_L1_approx hq (by positivity)
    choose g hg_cont hg_err using happrox
    have hgn_int : ∀ n, IntegrableOn (g n) I01 volume := fun n =>
      (hg_cont n).continuousOn.integrableOn_Icc
    have herr_tendsto : Tendsto (fun n : ℕ => ∫ t in I01, |q t - g n t|) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _)
        hg_err ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hθ_lim : Tendsto (fun n => pruferTheta (g n) (hgn_int n) μ 1) atTop
        (𝓝 (pruferTheta q hq μ 1)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (by simpa using herr_tendsto.const_mul C)
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hC (hgn_int n) 1 ⟨zero_le_one, le_rfl⟩
    exact ge_of_tendsto hθ_lim (Eventually.of_forall fun n =>
      pruferTheta_nonneg_of_continuous (hg_cont n) μ 1 ⟨zero_le_one, le_rfl⟩)
  exact lt_of_le_of_lt (hge0 (lam - 1)) (pruferTheta_strictMono hq (by linarith))

/-- For continuous `q` and `ω > 2 ∫ |q|`, `pruferTheta q (-ω²) 1 ≤ π`. -/
lemma pruferTheta_le_pi_of_continuous {q : ℝ → ℝ} (hq_cont : Continuous q)
    {ω : ℝ} (hω_pos : 0 < ω) (hω_gt : 2 * ∫ t in I01, |q t| < ω) :
    pruferTheta q hq_cont.continuousOn.integrableOn_Icc (-(ω ^ 2)) 1 ≤ Real.pi := by
  have hq : IntegrableOn q I01 volume := hq_cont.continuousOn.integrableOn_Icc
  let y := slY q hq (-(ω ^ 2))
  let z := slZ q hq (-(ω ^ 2))
  have hy_cont : Continuous y := slY_continuous hq (-(ω ^ 2))
  have hz_cont : Continuous z := slZ_continuous hq (-(ω ^ 2))
  -- Global integral extensions matching `y, z` on `I01`
  let yI : ℝ → ℝ := fun x => ∫ t in 0..x, z t
  let zI : ℝ → ℝ := fun x => 1 + ∫ t in 0..x, (q t - -(ω ^ 2)) * y t
  have hyI_eq : ∀ x ∈ I01, yI x = y x := fun x hx => (slYZ_eq hq (-(ω ^ 2)) x hx).1.symm
  have hzI_eq : ∀ x ∈ I01, zI x = z x := fun x hx => (slYZ_eq hq (-(ω ^ 2)) x hx).2.symm
  have hyI_deriv : ∀ x, HasDerivAt yI (z x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hz_cont.intervalIntegrable 0 x)
      (hz_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hz_cont.continuousAt
  have hqz_cont : Continuous (fun t => (q t - -(ω ^ 2)) * y t) :=
    (hq_cont.sub continuous_const).mul hy_cont
  have hzI_deriv : ∀ x, HasDerivAt zI ((q x - -(ω ^ 2)) * y x) x := fun x => by
    have h := intervalIntegral.integral_hasDerivAt_right (hqz_cont.intervalIntegrable 0 x)
      (hqz_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hqz_cont.continuousAt
    simpa [zI] using h.const_add 1
  -- Variation of parameters: `y(x) = sinh(ω x)/ω + ∫_0^x (sinh(ω(x-t))/ω) * q(t) * y(t) dt`
  have hvop : ∀ x ∈ I01, y x = Real.sinh (ω * x) / ω +
      ∫ t in 0..x, (Real.sinh (ω * (x - t)) / ω) * q t * y t := by
    intro x hx
    let φ : ℝ → ℝ := fun t => (Real.sinh (ω * (x - t)) / ω) * zI t + Real.cosh (ω * (x - t)) * yI t
    have hφ_deriv : ∀ t ∈ Set.uIcc 0 x,
        HasDerivAt φ ((Real.sinh (ω * (x - t)) / ω) * q t * y t) t := by
      intro t ht
      have ht_unit : t ∈ I01 := uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx ht
      have harg : HasDerivAt (fun s => ω * (x - s)) (-ω) t := by
        simpa using ((hasDerivAt_const t x).sub (hasDerivAt_id t)).const_mul ω
      have hsh : HasDerivAt (fun s => Real.sinh (ω * (x - s)) / ω) (-Real.cosh (ω * (x - t))) t := by
        have h1 : HasDerivAt (fun s => Real.sinh (ω * (x - s)) / ω)
            (Real.cosh (ω * (x - t)) * -ω / ω) t :=
          ((Real.hasDerivAt_sinh _).comp t harg).div_const ω
        exact h1.congr_deriv (by field_simp [hω_pos.ne'])
      have hch : HasDerivAt (fun s => Real.cosh (ω * (x - s))) (-ω * Real.sinh (ω * (x - t))) t := by
        have h1 : HasDerivAt (fun s => Real.cosh (ω * (x - s)))
            (Real.sinh (ω * (x - t)) * -ω) t :=
          (Real.hasDerivAt_cosh _).comp t harg
        exact h1.congr_deriv (by ring)
      have hcomb : HasDerivAt φ
          ((-Real.cosh (ω * (x - t)) * zI t + Real.sinh (ω * (x - t)) / ω * ((q t - -ω ^ 2) * y t)) +
            (-ω * Real.sinh (ω * (x - t)) * yI t + Real.cosh (ω * (x - t)) * z t)) t :=
        (hsh.mul (hzI_deriv t)).add (hch.mul (hyI_deriv t))
      refine hcomb.congr_deriv ?_
      rw [hyI_eq t ht_unit, hzI_eq t ht_unit]
      field_simp [hω_pos.ne']; ring
    have hcont_rhs : Continuous (fun t => (Real.sinh (ω * (x - t)) / ω) * q t * y t) :=
      (((Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id))).div_const ω).mul
        hq_cont).mul hy_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv
      (hcont_rhs.intervalIntegrable 0 x)
    have hφx : φ x = y x := by simp [φ, hyI_eq x hx]
    have hφ0 : φ 0 = Real.sinh (ω * x) / ω := by
      have hz0 : zI 0 = 1 := by simp [zI]
      have hy0 : yI 0 = 0 := by simp [yI]
      simp [φ, hz0, hy0]
    linarith
  -- Multiply by `ω * exp(-ω x)`: `u(x) := ω * exp(-ω x) * y(x)`
  let u : ℝ → ℝ := fun x => ω * Real.exp (-(ω * x)) * y x
  have hu_cont : Continuous u :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).mul hy_cont
  have hu_eq : ∀ x ∈ I01, u x = (1 - Real.exp (-(2 * ω * x))) / 2 +
      ∫ t in 0..x, ((1 - Real.exp (-(2 * ω * (x - t)))) / (2 * ω)) * q t * u t := by
    intro x hx
    have h1 := congrArg (fun v => ω * Real.exp (-(ω * x)) * v) (hvop x hx)
    dsimp only [u] at h1 ⊢
    rw [mul_add, ← intervalIntegral.integral_const_mul] at h1
    rw [h1]
    congr 1
    · rw [Real.sinh_eq]
      have hexp : Real.exp (-(ω * x)) * Real.exp (ω * x) = 1 := by
        rw [← Real.exp_add]; simp
      have hexp2 : Real.exp (-(ω * x)) * Real.exp (-(ω * x)) = Real.exp (-(2 * ω * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 : ω * Real.exp (-(ω * x)) * ((Real.exp (ω * x) - Real.exp (-(ω * x))) / 2 / ω) =
          (Real.exp (-(ω * x)) * Real.exp (ω * x) - Real.exp (-(ω * x)) * Real.exp (-(ω * x))) / 2 := by
        field_simp [hω_pos.ne']
      rw [h1, hexp, hexp2]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Real.sinh_eq]
      have hexp1 : Real.exp (-(ω * x)) * Real.exp (ω * (x - t)) = Real.exp (-(ω * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (-(ω * x)) * Real.exp (-(ω * (x - t))) =
          Real.exp (-(2 * ω * (x - t))) * Real.exp (-(ω * t)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h1 : ω * Real.exp (-(ω * x)) * ((Real.exp (ω * (x - t)) - Real.exp (-(ω * (x - t)))) / 2 / ω * q t * y t) =
          ((Real.exp (-(ω * x)) * Real.exp (ω * (x - t)) -
            Real.exp (-(ω * x)) * Real.exp (-(ω * (x - t)))) / (2 * ω)) * q t * (ω * y t) := by
        field_simp [hω_pos.ne']
      rw [h1, hexp1, hexp2]
      ring
  -- Uniform bound `|u x| ≤ 1` on `I01`
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hu_cont.abs.continuousOn
  set S : ℝ := |u x₀|
  have hS_le : ∀ x ∈ I01, |u x| ≤ S := fun x hx => hx₀_max hx
  have hS_le_one : S ≤ 1 := by
    have hq_nn : 0 ≤ ∫ t in I01, |q t| := setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
    have hkern_le : ∀ t ∈ Set.Icc (0 : ℝ) x₀,
        |((1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω)) * q t * u t| ≤ (1 / (2 * ω)) * |q t| * S := by
      intro t ht
      have hsub_nn : 0 ≤ x₀ - t := sub_nonneg.mpr ht.2
      have hexp_le : Real.exp (-(2 * ω * (x₀ - t))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hexp_pos : 0 < Real.exp (-(2 * ω * (x₀ - t))) := Real.exp_pos _
      have hf_nn : 0 ≤ (1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω) :=
        div_nonneg (by linarith) (by positivity)
      have hf_le : (1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω) ≤ 1 / (2 * ω) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [abs_mul, abs_mul, abs_of_nonneg hf_nn]
      have ht_unit : t ∈ I01 := ⟨ht.1, le_trans ht.2 hx₀_mem.2⟩
      calc ((1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω)) * |q t| * |u t|
          ≤ (1 / (2 * ω)) * |q t| * |u t| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)) (abs_nonneg _)
        _ ≤ (1 / (2 * ω)) * |q t| * S :=
            mul_le_mul_of_nonneg_left (hS_le t ht_unit) (mul_nonneg (by positivity) (abs_nonneg _))
    have hfirst_le : |(1 - Real.exp (-(2 * ω * x₀))) / 2| ≤ 1 / 2 := by
      have hexp_le : Real.exp (-(2 * ω * x₀)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hx₀_mem.1])
      have hexp_pos : 0 < Real.exp (-(2 * ω * x₀)) := Real.exp_pos _
      rw [abs_of_nonneg (div_nonneg (by linarith) (by norm_num))]
      linarith
    have hint_le : |∫ t in 0..x₀, ((1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω)) * q t * u t| ≤
        (1 / (2 * ω)) * (∫ t in I01, |q t|) * S := by
      have hcont_i : Continuous (fun t =>
          ((1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω)) * q t * u t) :=
        (((continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)).neg)).div_const _).mul
          hq_cont).mul hu_cont
      have hni : |∫ t in 0..x₀, ((1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω)) * q t * u t| ≤
          ∫ t in 0..x₀, |((1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω)) * q t * u t| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := fun t => ((1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω)) * q t * u t) hx₀_mem.1
      calc |∫ t in 0..x₀, ((1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω)) * q t * u t|
          ≤ ∫ t in 0..x₀, |((1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω)) * q t * u t| := hni
        _ ≤ ∫ t in 0..x₀, (1 / (2 * ω)) * |q t| * S :=
            intervalIntegral.integral_mono_on hx₀_mem.1 (hcont_i.abs.intervalIntegrable 0 x₀)
              (((hq_cont.abs.const_mul _).mul_const _).intervalIntegrable 0 x₀) hkern_le
        _ = (1 / (2 * ω)) * (∫ t in 0..x₀, |q t|) * S := by
            rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
        _ ≤ (1 / (2 * ω)) * (∫ t in I01, |q t|) * S := by
            have hle : ∫ t in 0..x₀, |q t| ≤ ∫ t in I01, |q t| := by
              rw [intervalIntegral.integral_of_le hx₀_mem.1]
              exact setIntegral_mono_set hq.abs (ae_of_all _ fun _ => abs_nonneg _)
                (Eventually.of_forall fun t ht => ⟨ht.1.le, le_trans ht.2 hx₀_mem.2⟩)
            have hS_nn : 0 ≤ S := abs_nonneg _
            have h12 : 0 ≤ 1 / (2 * ω) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle h12) hS_nn
    have hS_tri : S ≤ 1 / 2 + (1 / (2 * ω)) * (∫ t in I01, |q t|) * S := by
      calc S = |u x₀| := rfl
        _ = |(1 - Real.exp (-(2 * ω * x₀))) / 2 +
              ∫ t in 0..x₀, ((1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω)) * q t * u t| := by
              rw [hu_eq x₀ hx₀_mem]
        _ ≤ |(1 - Real.exp (-(2 * ω * x₀))) / 2| +
              |∫ t in 0..x₀, ((1 - Real.exp (-(2 * ω * (x₀ - t)))) / (2 * ω)) * q t * u t| :=
              abs_add_le _ _
        _ ≤ 1 / 2 + (1 / (2 * ω)) * (∫ t in I01, |q t|) * S := add_le_add hfirst_le hint_le
    have hfrac : (1 / (2 * ω)) * (∫ t in I01, |q t|) < 1 / 4 := by
      rw [one_div, inv_mul_lt_iff₀ (by positivity)]
      linarith
    nlinarith [abs_nonneg (u x₀)]
  -- Deduce `y x > 0` for all `x ∈ (0, 1]`
  have hy_pos : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < y x := by
    intro x hx
    have hx_unit : x ∈ I01 := ⟨hx.1.le, hx.2⟩
    have h1m_pos : 0 < 1 - Real.exp (-(2 * ω * x)) := by
      have : Real.exp (-(2 * ω * x)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hx.1])
      linarith
    have herr : |∫ t in 0..x, ((1 - Real.exp (-(2 * ω * (x - t)))) / (2 * ω)) * q t * u t| ≤
        ((1 - Real.exp (-(2 * ω * x))) / (2 * ω)) * (∫ t in I01, |q t|) := by
      have hcont_i : Continuous (fun t =>
          ((1 - Real.exp (-(2 * ω * (x - t)))) / (2 * ω)) * q t * u t) :=
        (((continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)).neg)).div_const _).mul
          hq_cont).mul hu_cont
      have hni : |∫ t in 0..x, ((1 - Real.exp (-(2 * ω * (x - t)))) / (2 * ω)) * q t * u t| ≤
          ∫ t in 0..x, |((1 - Real.exp (-(2 * ω * (x - t)))) / (2 * ω)) * q t * u t| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := fun t => ((1 - Real.exp (-(2 * ω * (x - t)))) / (2 * ω)) * q t * u t) hx.1.le
      calc |∫ t in 0..x, ((1 - Real.exp (-(2 * ω * (x - t)))) / (2 * ω)) * q t * u t|
          ≤ ∫ t in 0..x, |((1 - Real.exp (-(2 * ω * (x - t)))) / (2 * ω)) * q t * u t| := hni
        _ ≤ ∫ t in 0..x, ((1 - Real.exp (-(2 * ω * x))) / (2 * ω)) * |q t| := by
            refine intervalIntegral.integral_mono_on hx.1.le (hcont_i.abs.intervalIntegrable 0 x)
              ((hq_cont.abs.const_mul _).intervalIntegrable 0 x) fun t ht => ?_
            have hsub_nn : 0 ≤ x - t := sub_nonneg.mpr ht.2
            have hexp_le1 : Real.exp (-(2 * ω * (x - t))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith)
            have hexp_ge : Real.exp (-(2 * ω * x)) ≤ Real.exp (-(2 * ω * (x - t))) :=
              Real.exp_le_exp.mpr (by nlinarith [ht.1])
            have hf_nn : 0 ≤ (1 - Real.exp (-(2 * ω * (x - t)))) / (2 * ω) :=
              div_nonneg (by linarith) (by positivity)
            have hf_le : (1 - Real.exp (-(2 * ω * (x - t)))) / (2 * ω) ≤
                (1 - Real.exp (-(2 * ω * x))) / (2 * ω) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            rw [abs_mul, abs_mul, abs_of_nonneg hf_nn]
            have hu_le : |u t| ≤ 1 := (hS_le t ⟨ht.1, le_trans ht.2 hx.2⟩).trans hS_le_one
            calc ((1 - Real.exp (-(2 * ω * (x - t)))) / (2 * ω)) * |q t| * |u t|
                ≤ ((1 - Real.exp (-(2 * ω * x))) / (2 * ω)) * |q t| * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)) hu_le
                    (abs_nonneg _) (mul_nonneg (div_nonneg h1m_pos.le (by positivity)) (abs_nonneg _))
              _ = ((1 - Real.exp (-(2 * ω * x))) / (2 * ω)) * |q t| := mul_one _
        _ = ((1 - Real.exp (-(2 * ω * x))) / (2 * ω)) * ∫ t in 0..x, |q t| :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ ((1 - Real.exp (-(2 * ω * x))) / (2 * ω)) * ∫ t in I01, |q t| := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg h1m_pos.le (by positivity))
            rw [intervalIntegral.integral_of_le hx.1.le]
            exact setIntegral_mono_set hq.abs (ae_of_all _ fun _ => abs_nonneg _)
              (Eventually.of_forall fun t ht => ⟨ht.1.le, le_trans ht.2 hx.2⟩)
    have hcoeff : ((1 - Real.exp (-(2 * ω * x))) / (2 * ω)) * (∫ t in I01, |q t|) <
        (1 - Real.exp (-(2 * ω * x))) / 4 := by
      have h1 : (∫ t in I01, |q t|) / (2 * ω) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have heq : ((1 - Real.exp (-(2 * ω * x))) / (2 * ω)) * (∫ t in I01, |q t|) =
          (1 - Real.exp (-(2 * ω * x))) * ((∫ t in I01, |q t|) / (2 * ω)) := by ring
      rw [heq]; nlinarith
    have hu_pos : 0 < u x := by
      rw [hu_eq x hx_unit]
      have := (abs_le.mp herr).1
      linarith
    have hfac_pos : 0 < ω * Real.exp (-(ω * x)) := mul_pos hω_pos (Real.exp_pos _)
    exact pos_of_mul_pos_right hu_pos hfac_pos.le
  -- Now deduce `pruferTheta q hq (-ω²) 1 ≤ π` by IVT!
  by_contra hgt
  push Not at hgt
  have hθ0 : pruferTheta q hq (-(ω ^ 2)) 0 = 0 := pruferTheta_zero hq _
  have hivt : Real.pi ∈ pruferTheta q hq (-(ω ^ 2)) '' Set.Icc (0 : ℝ) 1 := by
    apply intermediate_value_Icc zero_le_one (pruferTheta_continuous hq (-(ω ^ 2))).continuousOn
    rw [hθ0]
    exact ⟨Real.pi_pos.le, hgt.le⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := hivt
  have hc_pos : 0 < c := lt_of_le_of_ne hc_mem.1 fun heq => by
    rw [← heq, hθ0] at hc_eq; linarith [Real.pi_pos]
  have hyc_pos : 0 < y c := hy_pos c ⟨hc_pos, hc_mem.2⟩
  have hyc_zero : y c = 0 := by
    dsimp only [y]
    rw [(slYZ_eq_prufer_of_continuous hq_cont (-(ω ^ 2)) c hc_mem).1, hc_eq, Real.sin_pi, mul_zero]
  linarith

lemma exists_pruferTheta_one_lt_pi {q : ℝ → ℝ} (hq : IntegrableOn q I01 volume) :
    ∃ lam : ℝ, pruferTheta q hq lam 1 < Real.pi := by
  set ω : ℝ := max 1 (2 * (∫ t in I01, |q t|) + 1)
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hω_gt : 2 * (∫ t in I01, |q t|) + 1 ≤ ω := le_max_right _ _
  -- Approximate `q` by continuous `g_n` with `∫ |q - g_n| ≤ 1 / (4 * (n + 1))`
  obtain ⟨C, _, hC⟩ := pruferTheta_L1_stability hq (-(ω ^ 2))
  have happrox : ∀ n : ℕ, ∃ g : ℝ → ℝ, Continuous g ∧
      ∫ t in I01, |q t - g t| ≤ 1 / (4 * ((n : ℝ) + 1)) :=
    fun n => exists_continuous_L1_approx hq (by positivity)
  choose g hg_cont hg_err using happrox
  have hgn_int : ∀ n, IntegrableOn (g n) I01 volume := fun n =>
    (hg_cont n).continuousOn.integrableOn_Icc
  have herr_tendsto : Tendsto (fun n : ℕ => ∫ t in I01, |q t - g n t|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _)
      hg_err ?_
    have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
    exact hdiv
  have hθ_lim : Tendsto (fun n => pruferTheta (g n) (hgn_int n) (-(ω ^ 2)) 1) atTop
      (𝓝 (pruferTheta q hq (-(ω ^ 2)) 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using herr_tendsto.const_mul C)
    rw [Real.norm_eq_abs, abs_sub_comm]; exact hC (hgn_int n) 1 ⟨zero_le_one, le_rfl⟩
  have hle_pi : pruferTheta q hq (-(ω ^ 2)) 1 ≤ Real.pi := by
    refine le_of_tendsto hθ_lim (Eventually.of_forall fun n => ?_)
    refine pruferTheta_le_pi_of_continuous (hg_cont n) hω_pos ?_
    have hg_bd : ∫ t in I01, |g n t| ≤ (∫ t in I01, |q t|) + ∫ t in I01, |q t - g n t| := by
      have hqgn : IntegrableOn (fun t => |q t - g n t|) I01 volume := (hq.sub (hgn_int n)).abs
      rw [← integral_add hq.abs hqgn]
      refine setIntegral_mono_on (hgn_int n).abs (hq.abs.add hqgn)
        measurableSet_Icc fun t _ => ?_
      calc |g n t| = |q t - (q t - g n t)| := by ring_nf
        _ ≤ |q t| + |q t - g n t| := abs_sub _ _
    have h4 : ∫ t in I01, |q t - g n t| ≤ 1 / 4 := by
      refine (hg_err n).trans ?_
      have : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_div_le_one_div_of_le (by norm_num) this
    linarith
  exact ⟨-(ω ^ 2) - 1, lt_of_lt_of_le (pruferTheta_strictMono hq (by linarith)) hle_pi⟩

/-- Winding-angle lemma: a continuous angle starting at `0` with `cos > 0` everywhere stays in `(-π/2, π/2)`. -/
lemma abs_lt_pi_div_two_of_cos_pos {Δ : ℝ → ℝ} (hΔ_cont : ContinuousOn Δ I01)
    (hΔ0 : Δ 0 = 0) (hcos : ∀ x ∈ I01, 0 < Real.cos (Δ x)) :
    ∀ x ∈ I01, |Δ x| < Real.pi / 2 := by
  intro x hx
  by_contra hge
  push Not at hge
  rw [le_abs] at hge
  rcases hge with hpos | hneg
  · have hivt : Real.pi / 2 ∈ Δ '' Set.Icc (0 : ℝ) x := by
      apply intermediate_value_Icc hx.1 (hΔ_cont.mono fun t ht => ⟨ht.1, le_trans ht.2 hx.2⟩)
      rw [hΔ0]; exact ⟨by linarith [Real.pi_pos], hpos⟩
    obtain ⟨c, hc, hceq⟩ := hivt
    have hc_pos := hcos c ⟨hc.1, le_trans hc.2 hx.2⟩
    rw [hceq, Real.cos_pi_div_two] at hc_pos
    exact lt_irrefl 0 hc_pos
  · have hivt : -(Real.pi / 2) ∈ Δ '' Set.Icc (0 : ℝ) x := by
      apply intermediate_value_Icc' hx.1 (hΔ_cont.mono fun t ht => ⟨ht.1, le_trans ht.2 hx.2⟩)
      rw [hΔ0]; exact ⟨by linarith, by linarith [Real.pi_pos]⟩
    obtain ⟨c, hc, hceq⟩ := hivt
    have hc_pos := hcos c ⟨hc.1, le_trans hc.2 hx.2⟩
    rw [hceq, Real.cos_neg, Real.cos_pi_div_two] at hc_pos
    exact lt_irrefl 0 hc_pos

/-- Characterization of Dirichlet eigenvalues via Prüfer angle at `x = 1`. -/
lemma isDirichletEigenvalue_iff_exists_nat_mul_pi {q : ℝ → ℝ}
    (hq : IntegrableOn q I01 volume) (lam : ℝ) :
    IsDirichletEigenvalue q lam ↔ ∃ k : ℕ, 0 < k ∧ pruferTheta q hq lam 1 = (k : ℝ) * Real.pi := by
  rw [isDirichletEigenvalue_iff_slY_one_eq_zero hq lam,
    (slYZ_eq_prufer hq lam 1 ⟨zero_le_one, le_rfl⟩).1,
    mul_eq_zero_iff_left (pruferRho_pos hq lam 1).ne', Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hpos : 0 < pruferTheta q hq lam 1 := pruferTheta_one_pos hq lam
    rw [← hn] at hpos
    have hn_pos : (0 : ℝ) < n := pos_of_mul_pos_left hpos Real.pi_pos.le
    have hn_int : (0 : ℤ) < n := by exact_mod_cast hn_pos
    refine ⟨n.toNat, by omega, ?_⟩
    rw [← hn]; congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn_int.le).symm
  · rintro ⟨k, _, hk⟩
    exact ⟨(k : ℤ), by simpa using hk.symm⟩

/-- Exact Prüfer characterization of the `m`-th Dirichlet eigenvalue (`m ≥ 1`). -/
lemma isNthDirichletEigenvalue_iff_pruferTheta {q : ℝ → ℝ}
    (hq : IntegrableOn q I01 volume) {m : ℕ} (hm : 0 < m) (lam : ℝ) :
    IsNthDirichletEigenvalue q m lam ↔ pruferTheta q hq lam 1 = (m : ℝ) * Real.pi := by
  have hcount : ∀ {k : ℕ} (hk : 0 < k) (hθk : pruferTheta q hq lam 1 = (k : ℝ) * Real.pi),
      let below := {t : ℝ | t < lam ∧ IsDirichletEigenvalue q t}
      below.Finite ∧ below.ncard = k - 1 := by
    intro k hk hθk
    dsimp only
    let below := {t : ℝ | t < lam ∧ IsDirichletEigenvalue q t}
    -- Build bijection between `Finset.Ico 1 k` and `below`
    obtain ⟨lam₀, hlam₀⟩ := exists_pruferTheta_one_lt_pi hq
    have hlam₀_lt : lam₀ < lam := by
      by_contra hge
      push Not at hge
      have hle := (pruferTheta_strictMono hq).monotone hge
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    have hhit : ∀ j ∈ Finset.Ico 1 k, ∃ t ∈ below, pruferTheta q hq t 1 = (j : ℝ) * Real.pi := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hj_lt : (j : ℝ) < (k : ℝ) := by exact_mod_cast hj.2
      have hivt : (j : ℝ) * Real.pi ∈ (fun t => pruferTheta q hq t 1) '' Set.Icc lam₀ lam := by
        apply intermediate_value_Icc hlam₀_lt.le (pruferTheta_continuous_in_lam hq).continuousOn
        constructor
        · nlinarith [Real.pi_pos]
        · rw [hθk]; nlinarith [Real.pi_pos]
      obtain ⟨t, ht_mem, ht_eq⟩ := hivt
      have ht_lt : t < lam := lt_of_le_of_ne ht_mem.2 fun heq => by
        dsimp only at ht_eq; rw [heq, hθk] at ht_eq; nlinarith [Real.pi_pos]
      have ht_eig : IsDirichletEigenvalue q t :=
        (isDirichletEigenvalue_iff_exists_nat_mul_pi hq t).mpr ⟨j, hj.1, ht_eq⟩
      exact ⟨t, ⟨ht_lt, ht_eig⟩, ht_eq⟩
    -- Map `below → ℕ` sending `t` to `j` with `θ(t) = j * π`, landing in `Finset.Ico 1 k`
    have hmem_map : ∀ t ∈ below, ∃ j ∈ Finset.Ico 1 k, pruferTheta q hq t 1 = (j : ℝ) * Real.pi := by
      intro t ⟨ht_lt, ht_eig⟩
      obtain ⟨j, hj_pos, hj_eq⟩ := (isDirichletEigenvalue_iff_exists_nat_mul_pi hq t).mp ht_eig
      have hj_lt_r : (j : ℝ) * Real.pi < (k : ℝ) * Real.pi := by
        rw [← hj_eq, ← hθk]; exact pruferTheta_strictMono hq ht_lt
      have hj_lt : j < k := by
        have : (j : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right hj_lt_r Real.pi_pos.le
        exact_mod_cast this
      exact ⟨j, Finset.mem_Ico.mpr ⟨hj_pos, hj_lt⟩, hj_eq⟩
    -- Define `f : ℕ → ℝ` choosing the unique `t` for `j ∈ Ico 1 k`
    classical
    let f : ℕ → ℝ := fun j =>
      if h : j ∈ Finset.Ico 1 k then Classical.choose (hhit j h) else 0
    have hf_img : f '' (Finset.Ico 1 k : Set ℕ) = below := by
      ext t
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hj' : j ∈ Finset.Ico 1 k := hj
        dsimp only [f]
        rw [dif_pos hj']
        exact (Classical.choose_spec (hhit j hj')).1
      · intro ht
        obtain ⟨j, hj, hjeq⟩ := hmem_map t ht
        refine ⟨j, hj, ?_⟩
        have hspec := Classical.choose_spec (hhit j hj)
        have hfeq : f j = Classical.choose (hhit j hj) := dif_pos hj
        rw [hfeq]
        exact (pruferTheta_strictMono hq).injective (hspec.2.trans hjeq.symm)
    have hf_inj : Set.InjOn f (Finset.Ico 1 k : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hj₁' : j₁ ∈ Finset.Ico 1 k := hj₁
      have hj₂' : j₂ ∈ Finset.Ico 1 k := hj₂
      have h1 := (Classical.choose_spec (hhit j₁ hj₁')).2
      have h2 := (Classical.choose_spec (hhit j₂ hj₂')).2
      dsimp only [f] at heq
      rw [dif_pos hj₁', dif_pos hj₂'] at heq
      rw [heq] at h1
      have hmul : (j₁ : ℝ) * Real.pi = (j₂ : ℝ) * Real.pi := h1.symm.trans h2
      have hcast : (j₁ : ℝ) = (j₂ : ℝ) := mul_right_cancel₀ Real.pi_pos.ne' hmul
      exact_mod_cast hcast
    constructor
    · change below.Finite
      rw [← hf_img]
      exact (Finset.finite_toSet _).image f
    · change below.ncard = k - 1
      rw [← hf_img, hf_inj.ncard_image, Set.ncard_coe_finset, Nat.card_Ico]
  constructor
  · intro ⟨heig, _, hcard⟩
    obtain ⟨k, hk_pos, hk_eq⟩ := (isDirichletEigenvalue_iff_exists_nat_mul_pi hq lam).mp heig
    have hc := (hcount hk_pos hk_eq).2
    have hkm : k = m := by omega
    rwa [← hkm]
  · intro hθm
    have heig : IsDirichletEigenvalue q lam :=
      (isDirichletEigenvalue_iff_exists_nat_mul_pi hq lam).mpr ⟨m, hm, hθm⟩
    have hc := hcount hm hθm
    exact ⟨heig, hc.1, hc.2⟩

/-- Non-emptiness witness: the constant potential `q ≡ eigenvalue - (m * π)²` has `m`-th eigenvalue `eigenvalue`. -/
lemma exists_const_nthDirichletEigenvalue (p : ℝ≥0∞) {m : ℕ} (hm : 0 < m) (eigenvalue : ℝ) :
    ∃ q : ℝ → ℝ, MemLp q p unitMeasure ∧ IsNthDirichletEigenvalue q m eigenvalue := by
  set ω : ℝ := (m : ℝ) * Real.pi
  have hω_pos : 0 < ω := mul_pos (by exact_mod_cast hm) Real.pi_pos
  let q : ℝ → ℝ := fun _ => eigenvalue - ω ^ 2
  have hq_mem : MemLp q p unitMeasure := memLp_const _
  have hq_int : IntegrableOn q I01 volume := integrableOn_const_I01 _
  refine ⟨q, hq_mem, ?_⟩
  rw [isNthDirichletEigenvalue_iff_pruferTheta hq_int hm eigenvalue]
  -- Explicit solution `y(x) = sin(ω x) / ω`, `z(x) = cos(ω x)`
  let y : ℝ → ℝ := fun x => Real.sin (ω * x) / ω
  let z : ℝ → ℝ := fun x => Real.cos (ω * x)
  have hy_cont : Continuous y := (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const ω
  have hz_cont : Continuous z := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsol : ∀ x ∈ I01, y x = (∫ t in 0..x, z t) ∧ z x = 1 + ∫ t in 0..x, (q t - eigenvalue) * y t := by
    intro x _
    constructor
    · have hd : ∀ t ∈ Set.uIcc 0 x, HasDerivAt y (z t) t := fun t _ => by
        have h1 : HasDerivAt y (Real.cos (ω * t) * ω / ω) t :=
          ((Real.hasDerivAt_sin (ω * t)).comp t
            (by simpa using (hasDerivAt_id t).const_mul ω)).div_const ω
        exact h1.congr_deriv (by dsimp only [z]; field_simp [hω_pos.ne'])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hz_cont.intervalIntegrable 0 x)
      have hy0 : y 0 = 0 := by simp [y]
      linarith
    · have hd : ∀ t ∈ Set.uIcc 0 x, HasDerivAt z ((q t - eigenvalue) * y t) t := fun t _ => by
        have h1 : HasDerivAt z (-Real.sin (ω * t) * ω) t :=
          (Real.hasDerivAt_cos (ω * t)).comp t
            (by simpa using (hasDerivAt_id t).const_mul ω)
        exact h1.congr_deriv (by dsimp only [q, y]; field_simp [hω_pos.ne']; ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.sub continuous_const).mul hy_cont).intervalIntegrable 0 x)
      have hz0 : z 0 = 1 := by simp [z]
      linarith
  have huniq := slYZ_unique hq_int eigenvalue hy_cont.continuousOn hz_cont.continuousOn hsol
  -- Compare `pruferTheta q hq_int eigenvalue x` with `ω * x` via winding-angle lemma!
  let Δ : ℝ → ℝ := fun x => pruferTheta q hq_int eigenvalue x - ω * x
  have hΔ_cont : ContinuousOn Δ I01 :=
    ((pruferTheta_continuous hq_int eigenvalue).sub (continuous_const.mul continuous_id)).continuousOn
  have hΔ0 : Δ 0 = 0 := by simp [Δ, pruferTheta_zero]
  have hcos_pos : ∀ x ∈ I01, 0 < Real.cos (Δ x) := by
    intro x hx
    dsimp only [Δ]
    rw [Real.cos_sub]
    have hρ_pos := pruferRho_pos hq_int eigenvalue x
    have hpy := (slYZ_eq_prufer hq_int eigenvalue x hx).1
    have hpz := (slYZ_eq_prufer hq_int eigenvalue x hx).2
    have hyeq : slY q hq_int eigenvalue x = Real.sin (ω * x) / ω := (huniq x hx).1.symm
    have hzeq : slZ q hq_int eigenvalue x = Real.cos (ω * x) := (huniq x hx).2.symm
    have hcos_eq : Real.cos (pruferTheta q hq_int eigenvalue x) =
        Real.cos (ω * x) / pruferRho q hq_int eigenvalue x := by
      rw [eq_div_iff hρ_pos.ne', mul_comm, ← hpz, hzeq]
    have hsin_eq : Real.sin (pruferTheta q hq_int eigenvalue x) =
        Real.sin (ω * x) / (ω * pruferRho q hq_int eigenvalue x) := by
      rw [eq_div_iff (mul_pos hω_pos hρ_pos).ne']
      have : pruferRho q hq_int eigenvalue x * Real.sin (pruferTheta q hq_int eigenvalue x) =
          Real.sin (ω * x) / ω := hpy.symm.trans hyeq
      field_simp [hω_pos.ne'] at this ⊢
      linarith
    rw [hcos_eq, hsin_eq]
    have hnum_pos : 0 < Real.cos (ω * x) ^ 2 + Real.sin (ω * x) ^ 2 / ω := by
      have hsc := Real.sin_sq_add_cos_sq (ω * x)
      have hmin_pos : 0 < min 1 (1 / ω) := lt_min zero_lt_one (one_div_pos.mpr hω_pos)
      have h1 : min 1 (1 / ω) * Real.cos (ω * x) ^ 2 ≤ Real.cos (ω * x) ^ 2 := by
        nlinarith [min_le_left (1 : ℝ) (1 / ω), sq_nonneg (Real.cos (ω * x))]
      have h2 : min 1 (1 / ω) * Real.sin (ω * x) ^ 2 ≤ Real.sin (ω * x) ^ 2 / ω := by
        have : Real.sin (ω * x) ^ 2 / ω = (1 / ω) * Real.sin (ω * x) ^ 2 := by ring
        rw [this]
        nlinarith [min_le_right (1 : ℝ) (1 / ω), sq_nonneg (Real.sin (ω * x))]
      nlinarith
    have hrew : Real.cos (ω * x) / pruferRho q hq_int eigenvalue x * Real.cos (ω * x) +
        Real.sin (ω * x) / (ω * pruferRho q hq_int eigenvalue x) * Real.sin (ω * x) =
        (Real.cos (ω * x) ^ 2 + Real.sin (ω * x) ^ 2 / ω) / pruferRho q hq_int eigenvalue x := by
      field_simp [hω_pos.ne', hρ_pos.ne']
    rw [hrew]
    exact div_pos hnum_pos hρ_pos
  have habs := abs_lt_pi_div_two_of_cos_pos hΔ_cont hΔ0 hcos_pos 1 ⟨zero_le_one, le_rfl⟩
  have hy1 : slY q hq_int eigenvalue 1 = 0 := by
    rw [← (huniq 1 ⟨zero_le_one, le_rfl⟩).1]
    simp [y, ω, Real.sin_nat_mul_pi]
  have heig : IsDirichletEigenvalue q eigenvalue :=
    (isDirichletEigenvalue_iff_slY_one_eq_zero hq_int eigenvalue).mpr hy1
  obtain ⟨k, _, hk⟩ := (isDirichletEigenvalue_iff_exists_nat_mul_pi hq_int eigenvalue).mp heig
  dsimp only [Δ, ω] at habs
  rw [hk, mul_one] at habs
  have hkm_r : |(k : ℝ) - (m : ℝ)| < 1 / 2 := by
    have h1 : |(k : ℝ) * Real.pi - (m : ℝ) * Real.pi| = |(k : ℝ) - (m : ℝ)| * Real.pi := by
      rw [← sub_mul, abs_mul, abs_of_pos Real.pi_pos]
    rw [h1] at habs
    nlinarith [Real.pi_pos]
  have hkm : k = m := by
    have hlt := abs_lt.mp hkm_r
    have h1 : (k : ℤ) < (m : ℤ) + 1 := by
      have : ((k : ℤ) : ℝ) < ((m : ℤ) + 1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2 : (m : ℤ) < (k : ℤ) + 1 := by
      have : ((m : ℤ) : ℝ) < ((k : ℤ) + 1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  rw [hk, hkm]


lemma list_getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by simp [List.getD, hi]

/-! ### Section 4: Unified `L^p` (`1 < p ≤ ∞`) Primitive Compactness via Stieltjes + Radon–Nikodym -/

/-- Any open set `O ⊆ ℝ` is a countable union of open intervals `Ioo (a n) (b n)`. -/
lemma isOpen_eq_iUnion_Ioo {O : Set ℝ} (hO : IsOpen O) :
    ∃ a b : ℕ → ℝ, O = ⋃ n : ℕ, Set.Ioo (a n) (b n) := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat (ℚ × ℚ)
  let a : ℕ → ℝ := fun n =>
    if Set.Ioo ((enum n).1 : ℝ) ((enum n).2 : ℝ) ⊆ O then ((enum n).1 : ℝ) else 0
  let b : ℕ → ℝ := fun n =>
    if Set.Ioo ((enum n).1 : ℝ) ((enum n).2 : ℝ) ⊆ O then ((enum n).2 : ℝ) else 0
  refine ⟨a, b, ?_⟩
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO x hx
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show x < x + ε by linarith)
    have hsub : Set.Ioo (q₁ : ℝ) (q₂ : ℝ) ⊆ O := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    obtain ⟨n, hn⟩ := henum (q₁, q₂)
    refine ⟨n, ?_⟩
    dsimp only [a, b]
    rw [hn, if_pos hsub, if_pos hsub]
    exact ⟨hq₁b, hq₂a⟩
  · rintro ⟨n, hx⟩
    dsimp only [a, b] at hx
    by_cases hsub : Set.Ioo ((enum n).1 : ℝ) ((enum n).2 : ℝ) ⊆ O
    · rw [if_pos hsub, if_pos hsub] at hx
      exact hsub hx
    · rw [if_neg hsub, if_neg hsub] at hx
      linarith [hx.1, hx.2]

/-- Stieltjes + Radon–Nikodym recovery of a nonnegative density `wLim` from a uniform limit of
primitives of uniformly `L^p`-bounded nonnegative functions supported on `[0, 1]`. -/
lemma stieltjes_rn_of_limit {p : ℝ≥0∞} (hp : 1 < p) {M : ℝ} (hM : 0 ≤ M)
    (w : ℕ → ℝ → ℝ)
    (hw_nn : ∀ k t, 0 ≤ w k t)
    (hw_supp : ∀ k t, t ∉ I01 → w k t = 0)
    (hw_mem : ∀ k, MemLp (w k) p unitMeasure)
    (hw_bd : ∀ k, (eLpNorm (w k) p unitMeasure).toReal ≤ M)
    (W : ℝ → ℝ) (hW_cont : Continuous W) (hW_mono : Monotone W)
    (hW_zero : ∀ x ≤ 0, W x = 0) (hW_one : ∀ x ≥ 1, W x = W 1)
    (hW_lim : ∀ x : ℝ, Tendsto (fun k => ∫ t in (0 : ℝ)..x, w k t) atTop (𝓝 (W x))) :
    ∃ wLim : ℝ → ℝ, Measurable wLim ∧ (∀ t, 0 ≤ wLim t) ∧ (∀ t, t ∉ I01 → wLim t = 0) ∧
      Integrable wLim volume ∧ ∀ x : ℝ, W x = ∫ t in (0 : ℝ)..x, wLim t := by
  classical
  have hw_int_vol : ∀ k, Integrable (w k) volume := by
    intro k
    have hI01 : IntegrableOn (w k) I01 volume := memLp_integrableOn hp.le (hw_mem k)
    have hind : Integrable (I01.indicator (w k)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr hI01
    have heq : I01.indicator (w k) = w k := by
      ext t
      by_cases ht : t ∈ I01
      · simp [ht]
      · simp [ht, hw_supp k t ht]
    rwa [heq] at hind
  let Sf : StieltjesFunction ℝ :=
    { toFun := W
      mono' := hW_mono
      right_continuous' := fun x => hW_cont.continuousWithinAt }
  let μ : Measure ℝ := Sf.measure
  have hμ_Ioc : ∀ a b : ℝ, μ (Set.Ioc a b) = ENNReal.ofReal (W b - W a) := fun a b =>
    Sf.measure_Ioc a b
  -- `μ` has no atoms because `W` is continuous
  have hμ_singleton : ∀ a : ℝ, μ {a} = 0 := by
    intro a
    refine le_antisymm ?_ zero_le
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (W a - W (a - 1 / ((n : ℝ) + 1))))
        atTop (𝓝 (ENNReal.ofReal (W a - W a))) := by
      have harg : Tendsto (fun n : ℕ => a - 1 / ((n : ℝ) + 1)) atTop (𝓝 (a - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at harg
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub ((hW_cont.tendsto a).comp harg))
    rw [sub_self, ENNReal.ofReal_zero] at htend
    refine ge_of_tendsto htend (Eventually.of_forall fun n => ?_)
    have hsub : ({a} : Set ℝ) ⊆ Set.Ioc (a - 1 / ((n : ℝ) + 1)) a := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity], le_rfl⟩
    exact (measure_mono hsub).trans_eq (hμ_Ioc _ _)
  have hμ_Iic0 : μ (Set.Iic 0) = 0 := by
    have hunion : Set.Iic (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (-(n : ℝ)) 0 := by
      ext x; simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (-x)
        exact ⟨n, by linarith, hx⟩
      · rintro ⟨_, _, hx⟩; exact hx
    rw [hunion]
    refine le_antisymm ((measure_iUnion_le _).trans ?_) zero_le
    have h0 : ∀ n : ℕ, μ (Set.Ioc (-(n : ℝ)) 0) = 0 := fun n => by
      rw [hμ_Ioc, hW_zero 0 le_rfl, hW_zero (-(n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        sub_self, ENNReal.ofReal_zero]
    simp [h0]
  have hμ_Ioi1 : μ (Set.Ioi 1) = 0 := by
    have hunion : Set.Ioi (1 : ℝ) = ⋃ n : ℕ, Set.Ioc 1 ((n : ℝ) + 1) := by
      ext x; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt x
        exact ⟨n, hx, by linarith⟩
      · rintro ⟨_, hx, _⟩; exact hx
    rw [hunion]
    refine le_antisymm ((measure_iUnion_le _).trans ?_) zero_le
    have h0 : ∀ n : ℕ, μ (Set.Ioc 1 ((n : ℝ) + 1)) = 0 := fun n => by
      rw [hμ_Ioc, hW_one ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        sub_self, ENNReal.ofReal_zero]
    simp [h0]
  have hμ_compl : μ (I01ᶜ) = 0 := by
    have hsub : I01ᶜ ⊆ Set.Iic (0 : ℝ) ∪ Set.Ioi 1 := by
      intro x hx
      simp only [Set.mem_compl_iff, I01, Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with h1 | h2
      · exact Or.inl h1.le
      · exact Or.inr h2
    exact measure_mono_null hsub (measure_union_null hμ_Iic0 hμ_Ioi1)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    have hcov : (Set.univ : Set ℝ) ⊆ Set.Iic (0 : ℝ) ∪ Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      intro x _
      by_cases h0 : x ≤ 0
      · exact Or.inl (Or.inl h0)
      · push Not at h0
        by_cases h1 : x ≤ 1
        · exact Or.inl (Or.inr ⟨h0, h1⟩)
        · push Not at h1; exact Or.inr h1
    calc μ Set.univ
        ≤ μ (Set.Iic (0 : ℝ) ∪ Set.Ioc 0 1 ∪ Set.Ioi 1) := measure_mono hcov
      _ ≤ μ (Set.Iic (0 : ℝ) ∪ Set.Ioc 0 1) + μ (Set.Ioi 1) := measure_union_le _ _
      _ ≤ (μ (Set.Iic 0) + μ (Set.Ioc 0 1)) + μ (Set.Ioi 1) := add_le_add (measure_union_le _ _) le_rfl
      _ = ENNReal.ofReal (W 1 - W 0) := by rw [hμ_Iic0, hμ_Ioi1, hμ_Ioc]; simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- Limit of `∫ t in Ioc a b, w k t` equals `W b - W a` for `a ≤ b`
  have hIoc_lim : ∀ a b : ℝ, a ≤ b →
      Tendsto (fun k => ∫ t in Set.Ioc a b, w k t) atTop (𝓝 (W b - W a)) := by
    intro a b hab
    have heq : (fun k => ∫ t in Set.Ioc a b, w k t) =
        (fun k => (∫ t in (0 : ℝ)..b, w k t) - ∫ t in (0 : ℝ)..a, w k t) := by
      ext k
      rw [← intervalIntegral.integral_of_le hab]
      have h1 := (hw_int_vol k).intervalIntegrable (a := 0) (b := a)
      have h2 := (hw_int_vol k).intervalIntegrable (a := a) (b := b)
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    rw [heq]
    exact (hW_lim b).sub (hW_lim a)
  -- Bound on any finite union of open intervals `U = ⋃ i < N, Ioo (a i) (b i)`
  have hfin_Ioo : ∀ (a b : ℕ → ℝ) (N : ℕ),
      let U := ⋃ i ∈ Finset.range N, Set.Ioo (a i) (b i)
      volume U < ⊤ →
      μ U ≤ ENNReal.ofReal (M * (volume U).toReal ^ holderExp p) := by
    intro a b N U hU_fin
    let ptsSet : Finset ℝ := (Finset.range N).image a ∪ (Finset.range N).image b
    let pts : List ℝ := ptsSet.sort (· ≤ ·)
    have hpts_nodup : pts.Nodup := ptsSet.sort_nodup (· ≤ ·)
    have hpts_sorted : pts.Pairwise (· ≤ ·) := ptsSet.pairwise_sort (· ≤ ·)
    have hpts_strict : pts.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem] at hpts_sorted ⊢
      intro i j hi hj hij
      exact lt_of_le_of_ne (hpts_sorted i j hi hj hij)
        (fun heq => Nat.ne_of_lt hij <| Fin.mk_eq_mk.mp <|
          (List.nodup_iff_injective_getElem.mp hpts_nodup)
            (show pts[(⟨i, hi⟩ : Fin pts.length)] = pts[(⟨j, hj⟩ : Fin pts.length)] from heq))
    have hpts_mono : ∀ i j, i < j → j < pts.length → pts.getD i 0 < pts.getD j 0 := by
      intro i j hij hj
      have hi : i < pts.length := lt_trans hij hj
      rw [list_getD_eq _ _ hi, list_getD_eq _ _ hj]
      exact (List.pairwise_iff_getElem.mp hpts_strict) i j hi hj hij
    have hpts_mono_le : ∀ i j, i ≤ j → j < pts.length → pts.getD i 0 ≤ pts.getD j 0 := by
      intro i j hij hj
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (hpts_mono i j hlt hj).le
    let good : Finset ℕ := (Finset.range (pts.length - 1)).filter
      (fun j => Set.Ioo (pts.getD j 0) (pts.getD (j + 1) 0) ⊆ U)
    have hcov : U ⊆ (ptsSet : Set ℝ) ∪ ⋃ j ∈ good, Set.Ioc (pts.getD j 0) (pts.getD (j + 1) 0) := by
      intro x hx
      by_cases hxp : x ∈ ptsSet
      · exact Or.inl hxp
      · right
        simp only [U, Set.mem_iUnion, Finset.mem_range] at hx
        obtain ⟨i, hiN, hxi⟩ := hx
        have ha_mem : a i ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr
          (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_range.mpr hiN)))
        have hb_mem : b i ∈ pts := (Finset.mem_sort (· ≤ ·)).mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_range.mpr hiN)))
        obtain ⟨ka, hka_lt, hka_eq⟩ := List.getElem_of_mem ha_mem
        obtain ⟨kb, hkb_lt, hkb_eq⟩ := List.getElem_of_mem hb_mem
        let J : Finset ℕ := (Finset.range pts.length).filter (fun j => pts.getD j 0 < x)
        have hka_J : ka ∈ J := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hka_lt, by rw [list_getD_eq _ _ hka_lt, hka_eq]; exact hxi.1⟩
        let j₀ : ℕ := J.max' ⟨ka, hka_J⟩
        have hj₀_J : j₀ ∈ J := Finset.max'_mem J ⟨ka, hka_J⟩
        have hj₀_lt_len : j₀ < pts.length := Finset.mem_range.mp (Finset.mem_filter.mp hj₀_J).1
        have hj₀_lt_x : pts.getD j₀ 0 < x := (Finset.mem_filter.mp hj₀_J).2
        have hj₀_lt_kb : j₀ < kb := by
          by_contra hge
          push Not at hge
          have h1 : b i ≤ pts.getD j₀ 0 := by
            rw [← hkb_eq, ← list_getD_eq _ _ hkb_lt]
            exact hpts_mono_le kb j₀ hge hj₀_lt_len
          linarith [hxi.2]
        have hj₀1_lt_len : j₀ + 1 < pts.length := lt_of_le_of_lt hj₀_lt_kb hkb_lt
        have hx_le_j₀1 : x ≤ pts.getD (j₀ + 1) 0 := by
          by_contra hlt
          push Not at hlt
          have hmem : j₀ + 1 ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj₀1_lt_len, hlt⟩
          have hle := Finset.le_max' J (j₀ + 1) hmem
          omega
        have hx_lt_j₀1 : x < pts.getD (j₀ + 1) 0 := lt_of_le_of_ne hx_le_j₀1 fun heq => by
          apply hxp
          rw [heq, list_getD_eq _ _ hj₀1_lt_len]
          exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj₀1_lt_len)
        have ha_le : a i ≤ pts.getD j₀ 0 := by
          rw [← hka_eq, ← list_getD_eq _ _ hka_lt]
          exact hpts_mono_le ka j₀ (Finset.le_max' J ka hka_J) hj₀_lt_len
        have hb_ge : pts.getD (j₀ + 1) 0 ≤ b i := by
          rw [← hkb_eq, ← list_getD_eq _ _ hkb_lt]
          exact hpts_mono_le (j₀ + 1) kb hj₀_lt_kb hkb_lt
        have hj₀_good : j₀ ∈ good := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun y hy => ?_⟩
          refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hiN, ?_⟩⟩
          exact ⟨lt_of_le_of_lt ha_le hy.1, lt_of_lt_of_le hy.2 hb_ge⟩
        exact Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr ⟨hj₀_good, ⟨hj₀_lt_x, hx_lt_j₀1.le⟩⟩⟩
    have hμ_pts : μ (ptsSet : Set ℝ) = 0 := by
      have hfin : (ptsSet : Set ℝ).Finite := Finset.finite_toSet ptsSet
      rw [← Set.biUnion_of_singleton (ptsSet : Set ℝ)]
      exact (measure_biUnion_null_iff hfin.countable).mpr fun x _ => hμ_singleton x
    have hdisj : (good : Set ℕ).PairwiseDisjoint
        (fun j => Set.Ioc (pts.getD j 0) (pts.getD (j + 1) 0)) := by
      intro j₁ hj₁ j₂ hj₂ hne
      have hj₁_lt : j₁ + 1 < pts.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1; omega
      have hj₂_lt : j₂ + 1 < pts.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1; omega
      rw [Function.onFun, Set.disjoint_left]
      intro t ht₁ ht₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle := hpts_mono_le (j₁ + 1) j₂ hlt (by omega)
        linarith [ht₁.2, ht₂.1]
      · have hle := hpts_mono_le (j₂ + 1) j₁ hgt (by omega)
        linarith [ht₂.2, ht₁.1]
    have hgood_le : ∀ j ∈ good, pts.getD j 0 ≤ pts.getD (j + 1) 0 := fun j hj => by
      have hj_lt : j + 1 < pts.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
      exact (hpts_mono j (j + 1) (Nat.lt_succ_self j) hj_lt).le
    -- Volume of `⋃ j ∈ good, Ioc pts[j] pts[j+1]` is `≤ volume U`
    set Sgood : Set ℝ := ⋃ j ∈ good, Set.Ioc (pts.getD j 0) (pts.getD (j + 1) 0)
    have hvol_le : volume Sgood ≤ volume U := by
      have h1 : volume Sgood = ∑ j ∈ good, volume (Set.Ioc (pts.getD j 0) (pts.getD (j + 1) 0)) :=
        measure_biUnion_finset hdisj fun _ _ => measurableSet_Ioc
      have h2 : ∑ j ∈ good, volume (Set.Ioc (pts.getD j 0) (pts.getD (j + 1) 0)) =
          ∑ j ∈ good, volume (Set.Ioo (pts.getD j 0) (pts.getD (j + 1) 0)) :=
        Finset.sum_congr rfl fun j _ => by rw [Real.volume_Ioc, Real.volume_Ioo]
      have hdisj_oo : (good : Set ℕ).PairwiseDisjoint
          (fun j => Set.Ioo (pts.getD j 0) (pts.getD (j + 1) 0)) :=
        hdisj.mono fun _ => Set.Ioo_subset_Ioc_self
      have h3 : ∑ j ∈ good, volume (Set.Ioo (pts.getD j 0) (pts.getD (j + 1) 0)) =
          volume (⋃ j ∈ good, Set.Ioo (pts.getD j 0) (pts.getD (j + 1) 0)) :=
        (measure_biUnion_finset hdisj_oo fun _ _ => measurableSet_Ioo).symm
      rw [h1, h2, h3]
      exact measure_mono (Set.iUnion₂_subset fun j hj => (Finset.mem_filter.mp hj).2)
    -- Pass to the limit on `∑ j ∈ good, (W pts[j+1] - W pts[j])`
    have hsum_bd : ∑ j ∈ good, (W (pts.getD (j + 1) 0) - W (pts.getD j 0)) ≤
        M * (volume U).toReal ^ holderExp p := by
      have htend : Tendsto
          (fun k => ∑ j ∈ good, ∫ t in Set.Ioc (pts.getD j 0) (pts.getD (j + 1) 0), w k t)
          atTop (𝓝 (∑ j ∈ good, (W (pts.getD (j + 1) 0) - W (pts.getD j 0)))) :=
        tendsto_finsetSum good fun j hj => hIoc_lim _ _ (hgood_le j hj)
      refine le_of_tendsto htend (Eventually.of_forall fun k => ?_)
      have hsum_eq : ∑ j ∈ good, ∫ t in Set.Ioc (pts.getD j 0) (pts.getD (j + 1) 0), w k t =
          ∫ t in Sgood, w k t :=
        (integral_biUnion_finset good (fun _ _ => measurableSet_Ioc) hdisj
          (fun _ _ => (hw_int_vol k).integrableOn)).symm
      rw [hsum_eq]
      have hmeas_S : MeasurableSet Sgood := Finset.measurableSet_biUnion good fun _ _ => measurableSet_Ioc
      have hint_inter : ∫ t in Sgood, w k t = ∫ t in Sgood ∩ I01, |w k t| := by
        have h1 : ∫ t in Sgood, w k t = ∫ t in Sgood, I01.indicator (fun t => |w k t|) t := by
          refine setIntegral_congr_fun hmeas_S fun t _ => ?_
          by_cases ht : t ∈ I01
          · simp [ht, abs_of_nonneg (hw_nn k t)]
          · simp [ht, hw_supp k t ht]
        rw [h1, setIntegral_indicator measurableSet_Icc, Set.inter_comm]
      rw [hint_inter]
      have hstep1 := setIntegral_abs_le_eLpNorm hp (hw_mem k)
        (hmeas_S.inter measurableSet_Icc) Set.inter_subset_right
      have hvol_mono : (volume (Sgood ∩ I01)).toReal ≤ (volume U).toReal :=
        ENNReal.toReal_mono hU_fin.ne ((measure_mono Set.inter_subset_left).trans hvol_le)
      have hpow_mono : (volume (Sgood ∩ I01)).toReal ^ holderExp p ≤
          (volume U).toReal ^ holderExp p :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_mono (holderExp_pos hp).le
      calc ∫ t in Sgood ∩ I01, |w k t|
          ≤ (eLpNorm (w k) p unitMeasure).toReal * (volume (Sgood ∩ I01)).toReal ^ holderExp p := hstep1
        _ ≤ M * (volume U).toReal ^ holderExp p :=
            mul_le_mul (hw_bd k) hpow_mono (Real.rpow_nonneg ENNReal.toReal_nonneg _) hM
    -- Combine `μ U ≤ μ ptsSet + ∑ μ (Ioc ...)`
    calc μ U
        ≤ μ ((ptsSet : Set ℝ) ∪ Sgood) := measure_mono hcov
      _ ≤ μ (ptsSet : Set ℝ) + μ Sgood := measure_union_le _ _
      _ = ∑ j ∈ good, μ (Set.Ioc (pts.getD j 0) (pts.getD (j + 1) 0)) := by
            rw [hμ_pts, zero_add, measure_biUnion_finset hdisj fun _ _ => measurableSet_Ioc]
      _ = ∑ j ∈ good, ENNReal.ofReal (W (pts.getD (j + 1) 0) - W (pts.getD j 0)) :=
            Finset.sum_congr rfl fun j _ => hμ_Ioc _ _
      _ = ENNReal.ofReal (∑ j ∈ good, (W (pts.getD (j + 1) 0) - W (pts.getD j 0))) :=
            (ENNReal.ofReal_sum_of_nonneg fun j hj => sub_nonneg.mpr (hW_mono (hgood_le j hj))).symm
      _ ≤ ENNReal.ofReal (M * (volume U).toReal ^ holderExp p) := ENNReal.ofReal_le_ofReal hsum_bd
  -- Extend to arbitrary open `O` with `volume O < ⊤`
  have hopen_bd : ∀ O : Set ℝ, IsOpen O → volume O < ⊤ →
      μ O ≤ ENNReal.ofReal (M * (volume O).toReal ^ holderExp p) := by
    intro O hO hO_fin
    obtain ⟨a, b, hO_eq⟩ := isOpen_eq_iUnion_Ioo hO
    let Wseq : ℕ → Set ℝ := fun N => ⋃ i ∈ Finset.range N, Set.Ioo (a i) (b i)
    have hmono_W : Monotone Wseq := fun m n hmn =>
      Set.biUnion_subset_biUnion_left (Finset.range_mono hmn)
    have hO_union : O = ⋃ N : ℕ, Wseq N := by
      rw [hO_eq]
      ext x; simp only [Wseq, Set.mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨n, hx⟩; exact ⟨n + 1, n, Nat.lt_succ_self n, hx⟩
      · rintro ⟨_, n, _, hx⟩; exact ⟨n, hx⟩
    rw [hO_union, hmono_W.measure_iUnion]
    refine iSup_le fun N => ?_
    have hWN_sub : Wseq N ⊆ O := by rw [hO_union]; exact Set.subset_iUnion Wseq N
    have hWN_fin : volume (Wseq N) < ⊤ := lt_of_le_of_lt (measure_mono hWN_sub) hO_fin
    have h1 := hfin_Ioo a b N hWN_fin
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hvol_le : (volume (Wseq N)).toReal ≤ (volume (⋃ M, Wseq M)).toReal := by
      rw [← hO_union]
      exact ENNReal.toReal_mono hO_fin.ne (measure_mono hWN_sub)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_le (holderExp_pos hp).le) hM
  -- Absolute continuity `μ ≪ volume`
  have hμ_ac : μ ≪ volume := by
    rw [Measure.AbsolutelyContinuous]
    intro E hE0
    refine le_antisymm ?_ zero_le
    have hle_all : ∀ ε : ℝ, 0 < ε → μ E ≤ ENNReal.ofReal (M * ε ^ holderExp p) := by
      intro ε hε
      have hlt : volume E < ENNReal.ofReal ε := by rw [hE0]; exact ENNReal.ofReal_pos.mpr hε
      obtain ⟨O, hEO, hO_open, hO_lt⟩ := E.exists_isOpen_lt_of_lt (ENNReal.ofReal ε) hlt
      have hO_fin : volume O < ⊤ := lt_trans hO_lt ENNReal.ofReal_lt_top
      have hO_toReal : (volume O).toReal ≤ ε := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hO_lt.le
        rwa [ENNReal.toReal_ofReal hε.le] at this
      calc μ E ≤ μ O := measure_mono hEO
        _ ≤ ENNReal.ofReal (M * (volume O).toReal ^ holderExp p) := hopen_bd O hO_open hO_fin
        _ ≤ ENNReal.ofReal (M * ε ^ holderExp p) := ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow ENNReal.toReal_nonneg hO_toReal (holderExp_pos hp).le) hM)
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (M * (1 / ((n : ℝ) + 1)) ^ holderExp p))
        atTop (𝓝 (ENNReal.ofReal (M * (0 : ℝ) ^ holderExp p))) := by
      have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hrpow : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) ^ holderExp p) atTop
          (𝓝 ((0 : ℝ) ^ holderExp p)) :=
        (Real.continuousAt_rpow_const 0 (holderExp p) (Or.inr (holderExp_pos hp).le)).tendsto.comp hdiv
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hrpow.const_mul M)
    rw [Real.zero_rpow (holderExp_pos hp).ne', mul_zero, ENNReal.ofReal_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall fun n => hle_all _ (by positivity))
  -- Extract Radon–Nikodym density `wLim`
  have hwd : volume.withDensity (μ.rnDeriv volume) = μ := Measure.withDensity_rnDeriv_eq μ volume hμ_ac
  let wLim : ℝ → ℝ := fun t => if t ∈ I01 then (μ.rnDeriv volume t).toReal else 0
  have hwLim_meas : Measurable wLim :=
    ((Measure.measurable_rnDeriv μ volume).ennreal_toReal).ite measurableSet_Icc measurable_const
  have hwLim_nn : ∀ t, 0 ≤ wLim t := fun t => by
    dsimp only [wLim]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hwLim_supp : ∀ t, t ∉ I01 → wLim t = 0 := fun t ht => if_neg ht
  have hrn_zero_compl : ∀ᵐ t ∂(volume.restrict I01ᶜ), μ.rnDeriv volume t = 0 := by
    have h0 : ∫⁻ t in I01ᶜ, μ.rnDeriv volume t = 0 := by
      rw [← withDensity_apply _ measurableSet_Icc.compl, hwd]
      exact hμ_compl
    exact (lintegral_eq_zero_iff (Measure.measurable_rnDeriv μ volume)).mp h0
  have hofReal_ae : (fun t => ENNReal.ofReal (wLim t)) =ᵐ[volume] μ.rnDeriv volume := by
    have hlt_top := Measure.rnDeriv_lt_top μ volume
    have hcompl' : ∀ᵐ t ∂volume, t ∉ I01 → μ.rnDeriv volume t = 0 := by
      rwa [ae_restrict_iff' measurableSet_Icc.compl] at hrn_zero_compl
    filter_upwards [hlt_top, hcompl'] with t ht_top ht_compl
    by_cases ht : t ∈ I01
    · simp only [wLim, if_pos ht]
      exact ENNReal.ofReal_toReal ht_top.ne
    · simp only [wLim, if_neg ht, ENNReal.ofReal_zero, ht_compl ht]
  have hwLim_int : Integrable wLim volume := by
    refine ⟨hwLim_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun t => ‖wLim t‖ₑ) =ᵐ[volume] μ.rnDeriv volume := by
      filter_upwards [hofReal_ae] with t ht
      rw [Real.enorm_eq_ofReal (hwLim_nn t), ht]
    rw [lintegral_congr_ae heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd]
    exact measure_lt_top μ Set.univ
  refine ⟨wLim, hwLim_meas, hwLim_nn, hwLim_supp, hwLim_int, fun x => ?_⟩
  by_cases hx0 : x ≤ 0
  · rw [hW_zero x hx0]
    symm
    rw [intervalIntegral.integral_of_ge hx0]
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc x 0)), wLim t = 0 := by
      have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hne0] with t ht0 htm
      exact hwLim_supp t fun hm => ht0 (le_antisymm htm.2 hm.1)
    rw [setIntegral_congr_ae measurableSet_Ioc (by
      filter_upwards [ae_restrict_iff' measurableSet_Ioc |>.mp hae] with t ht htm; exact ht htm)]
    simp
  · push Not at hx0
    rw [intervalIntegral.integral_of_le hx0.le]
    have hpos_int : 0 ≤ ∫ t in Set.Ioc 0 x, wLim t :=
      setIntegral_nonneg measurableSet_Ioc fun t _ => hwLim_nn t
    have hof : ENNReal.ofReal (∫ t in Set.Ioc 0 x, wLim t) = ENNReal.ofReal (W x) := by
      rw [ofReal_integral_eq_lintegral_ofReal hwLim_int.integrableOn
        (ae_of_all _ fun t => hwLim_nn t)]
      rw [setLIntegral_congr_fun_ae measurableSet_Ioc (by
        filter_upwards [hofReal_ae] with t ht _; exact ht)]
      rw [← withDensity_apply _ measurableSet_Ioc, hwd, hμ_Ioc, hW_zero 0 le_rfl, sub_zero]
    have hW_nn : 0 ≤ W x := by rw [← hW_zero 0 le_rfl]; exact hW_mono hx0.le
    have htr := congrArg ENNReal.toReal hof
    rw [ENNReal.toReal_ofReal hpos_int, ENNReal.toReal_ofReal hW_nn] at htr
    exact htr.symm

/-- Unified `L^p` (`1 < p ≤ ∞`) primitive compactness and norm lower semicontinuity:
a sequence `u n` with `(eLpNorm (u n) p unitMeasure).toReal ≤ M + 1 / (n + 1)` has a subsequence
whose indefinite integrals converge uniformly on `[0, 1]` to those of a limit `uLim ∈ L^p` with
`(eLpNorm uLim p unitMeasure).toReal ≤ M`. -/
lemma lp_primitive_compactness {p : ℝ≥0∞} (hp : 1 < p) {M : ℝ} (hM : 0 ≤ M)
    (u : ℕ → ℝ → ℝ)
    (hu_mem : ∀ n, MemLp (u n) p unitMeasure)
    (hu_bd : ∀ n, (eLpNorm (u n) p unitMeasure).toReal ≤ M + 1 / ((n : ℝ) + 1)) :
    ∃ (φ : ℕ → ℕ) (uLim : ℝ → ℝ),
      StrictMono φ ∧
      MemLp uLim p unitMeasure ∧
      (eLpNorm uLim p unitMeasure).toReal ≤ M ∧
      ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ I01,
        |(∫ t in (0 : ℝ)..x, u (φ k) t) - ∫ t in (0 : ℝ)..x, uLim t| ≤ ε := by
  have hM1 : ∀ n, (eLpNorm (u n) p unitMeasure).toReal ≤ M + 1 := fun n => by
    refine (hu_bd n).trans ?_
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  have hM1_nn : 0 ≤ M + 1 := by linarith
  -- Use measurable representatives of `u n` zero-extended outside `I01`
  let v : ℕ → ℝ → ℝ := fun n => I01.indicator ((hu_mem n).aestronglyMeasurable.mk (u n))
  have hv_meas : ∀ n, Measurable (v n) := fun n =>
    ((hu_mem n).aestronglyMeasurable.stronglyMeasurable_mk.measurable).indicator measurableSet_Icc
  have hv_ae_unit : ∀ n, v n =ᵐ[unitMeasure] u n := by
    intro n
    have hmk := (hu_mem n).aestronglyMeasurable.ae_eq_mk
    change ∀ᵐ t ∂(volume.restrict I01), u n t = (hu_mem n).aestronglyMeasurable.mk (u n) t at hmk
    change ∀ᵐ t ∂(volume.restrict I01), v n t = u n t
    rw [ae_restrict_iff' measurableSet_Icc] at hmk ⊢
    filter_upwards [hmk] with t ht htm
    simp [v, htm, ht htm]
  have hv_supp : ∀ n t, t ∉ I01 → v n t = 0 := fun n t ht => Set.indicator_of_notMem ht _
  have hv_mem : ∀ n, MemLp (v n) p unitMeasure := fun n => (hu_mem n).ae_eq (hv_ae_unit n).symm
  have hv_eLp : ∀ n, eLpNorm (v n) p unitMeasure = eLpNorm (u n) p unitMeasure := fun n =>
    eLpNorm_congr_ae (hv_ae_unit n)
  have hv_int_eq : ∀ n, ∀ x ∈ I01, ∫ t in (0 : ℝ)..x, v n t = ∫ t in (0 : ℝ)..x, u n t := by
    intro n x hx
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    have hsub : Set.Ioc 0 x ⊆ I01 := fun t ht => ⟨ht.1.le, le_trans ht.2 hx.2⟩
    exact setIntegral_congr_ae measurableSet_Ioc (by
      have h : ∀ᵐ t ∂(volume.restrict I01), v n t = u n t := hv_ae_unit n
      rw [ae_restrict_iff' measurableSet_Icc] at h
      filter_upwards [h] with t ht htm
      exact ht (hsub htm))
  -- Split `v n = vp n - vm n`
  let vp : ℕ → ℝ → ℝ := fun n t => max (v n t) 0
  let vm : ℕ → ℝ → ℝ := fun n t => max (-(v n t)) 0
  have hvp_nn : ∀ n t, 0 ≤ vp n t := fun _ _ => le_max_right _ _
  have hvm_nn : ∀ n t, 0 ≤ vm n t := fun _ _ => le_max_right _ _
  have hvp_supp : ∀ n t, t ∉ I01 → vp n t = 0 := fun n t ht => by simp [vp, hv_supp n t ht]
  have hvm_supp : ∀ n t, t ∉ I01 → vm n t = 0 := fun n t ht => by simp [vm, hv_supp n t ht]
  have hvp_meas : ∀ n, Measurable (vp n) := fun n => (hv_meas n).max measurable_const
  have hvm_meas : ∀ n, Measurable (vm n) := fun n => (hv_meas n).neg.max measurable_const
  have hvp_le_abs : ∀ n t, ‖vp n t‖ ≤ ‖v n t‖ := fun n t => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hvp_nn n t)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hvm_le_abs : ∀ n t, ‖vm n t‖ ≤ ‖v n t‖ := fun n t => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hvm_nn n t)]
    exact max_le (by rw [← abs_neg]; exact le_abs_self _) (abs_nonneg _)
  have hvp_mem : ∀ n, MemLp (vp n) p unitMeasure := fun n =>
    (hv_mem n).mono (hvp_meas n).aestronglyMeasurable (ae_of_all _ (hvp_le_abs n))
  have hvm_mem : ∀ n, MemLp (vm n) p unitMeasure := fun n =>
    (hv_mem n).mono (hvm_meas n).aestronglyMeasurable (ae_of_all _ (hvm_le_abs n))
  have hvp_bd : ∀ n, (eLpNorm (vp n) p unitMeasure).toReal ≤ M + 1 := fun n => by
    have hle : eLpNorm (vp n) p unitMeasure ≤ eLpNorm (u n) p unitMeasure := by
      rw [← hv_eLp n]; exact eLpNorm_mono (hvp_le_abs n)
    exact (ENNReal.toReal_mono (hu_mem n).eLpNorm_ne_top hle).trans (hM1 n)
  have hvm_bd : ∀ n, (eLpNorm (vm n) p unitMeasure).toReal ≤ M + 1 := fun n => by
    have hle : eLpNorm (vm n) p unitMeasure ≤ eLpNorm (u n) p unitMeasure := by
      rw [← hv_eLp n]; exact eLpNorm_mono (hvm_le_abs n)
    exact (ENNReal.toReal_mono (hu_mem n).eLpNorm_ne_top hle).trans (hM1 n)
  have hvp_int : ∀ n, Integrable (vp n) volume := fun n => by
    have h1 := (integrable_indicator_iff measurableSet_Icc).mpr (memLp_integrableOn hp.le (hvp_mem n))
    have heq : I01.indicator (vp n) = vp n := by
      ext t; by_cases ht : t ∈ I01 <;> simp [ht, hvp_supp n t]
    rwa [heq] at h1
  have hvm_int : ∀ n, Integrable (vm n) volume := fun n => by
    have h1 := (integrable_indicator_iff measurableSet_Icc).mpr (memLp_integrableOn hp.le (hvm_mem n))
    have heq : I01.indicator (vm n) = vm n := by
      ext t; by_cases ht : t ∈ I01 <;> simp [ht, hvm_supp n t]
    rwa [heq] at h1
  -- Define primitives `Up n` and `Um n` on `ℝ`
  let Up : ℕ → ℝ → ℝ := fun n x => ∫ t in (0 : ℝ)..x, vp n t
  let Um : ℕ → ℝ → ℝ := fun n x => ∫ t in (0 : ℝ)..x, vm n t
  -- Helper: uniform Hölder bound & constant tails for nonnegative `w` supported on `I01`
  have hprim_props : ∀ (w : ℕ → ℝ → ℝ),
      (∀ n t, 0 ≤ w n t) → (∀ n t, t ∉ I01 → w n t = 0) →
      (∀ n, MemLp (w n) p unitMeasure) → (∀ n, (eLpNorm (w n) p unitMeasure).toReal ≤ M + 1) →
      (∀ n, Integrable (w n) volume) →
      (∀ n x, x ≤ 0 → ∫ t in (0 : ℝ)..x, w n t = 0) ∧
      (∀ n x, 1 ≤ x → ∫ t in (0 : ℝ)..x, w n t = ∫ t in (0 : ℝ)..1, w n t) ∧
      (∀ n, Monotone (fun x => ∫ t in (0 : ℝ)..x, w n t)) ∧
      (∀ n a b, a ≤ b →
        (∫ t in (0 : ℝ)..b, w n t) - (∫ t in (0 : ℝ)..a, w n t) ≤
          (M + 1) * (b - a) ^ holderExp p) := by
    intro w hnn hsupp hmem hbd hint
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n x hx
      rw [intervalIntegral.integral_of_ge hx]
      have h0 : ∀ᵐ t ∂(volume.restrict (Set.Ioc x 0)), w n t = 0 := by
        have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hne0] with t ht0 htm
        exact hsupp n t fun hm => ht0 (le_antisymm htm.2 hm.1)
      rw [setIntegral_congr_ae measurableSet_Ioc (by
        filter_upwards [ae_restrict_iff' measurableSet_Ioc |>.mp h0] with t ht htm; exact ht htm)]
      simp
    · intro n x hx
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hint n).intervalIntegrable (a := 0) (b := 1))
        ((hint n).intervalIntegrable (a := 1) (b := x))
      have htail : ∫ t in (1 : ℝ)..x, w n t = 0 := by
        rw [intervalIntegral.integral_of_le hx]
        have h0 : ∀ t ∈ Set.Ioc 1 x, w n t = 0 := fun t ht =>
          hsupp n t fun hm => by linarith [ht.1, hm.2]
        rw [setIntegral_congr_fun measurableSet_Ioc h0]; simp
      linarith
    · intro n a b hab
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hint n).intervalIntegrable (a := 0) (b := a))
        ((hint n).intervalIntegrable (a := a) (b := b))
      have hnn_ab : 0 ≤ ∫ t in a..b, w n t :=
        intervalIntegral.integral_nonneg hab fun t _ => hnn n t
      linarith
    · intro n a b hab
      have hdiff : (∫ t in (0 : ℝ)..b, w n t) - (∫ t in (0 : ℝ)..a, w n t) =
          ∫ t in Set.Ioc a b, w n t := by
        rw [← intervalIntegral.integral_of_le hab]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hint n).intervalIntegrable (a := 0) (b := a))
          ((hint n).intervalIntegrable (a := a) (b := b))
        linarith
      rw [hdiff]
      have h1 : ∫ t in Set.Ioc a b, w n t = ∫ t in Set.Ioc a b ∩ I01, |w n t| := by
        have h2 : ∫ t in Set.Ioc a b, w n t =
            ∫ t in Set.Ioc a b, I01.indicator (fun t => |w n t|) t := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
          by_cases ht : t ∈ I01
          · simp [ht, abs_of_nonneg (hnn n t)]
          · simp [ht, hsupp n t ht]
        rw [h2, setIntegral_indicator measurableSet_Icc, Set.inter_comm]
      rw [h1]
      have hstep := setIntegral_abs_le_eLpNorm hp (hmem n) (s := Set.Ioc a b ∩ I01)
        (measurableSet_Ioc.inter measurableSet_Icc) Set.inter_subset_right
      have hvol_le : (volume (Set.Ioc a b ∩ I01)).toReal ≤ b - a := by
        have hle1 : volume (Set.Ioc a b ∩ I01) ≤ volume (Set.Ioc a b) :=
          measure_mono Set.inter_subset_left
        rw [Real.volume_Ioc] at hle1
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1
        rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at htr
      calc ∫ t in Set.Ioc a b ∩ I01, |w n t|
          ≤ (eLpNorm (w n) p unitMeasure).toReal * (volume (Set.Ioc a b ∩ I01)).toReal ^ holderExp p := hstep
        _ ≤ (M + 1) * (b - a) ^ holderExp p :=
            mul_le_mul (hbd n)
              (Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_le (holderExp_pos hp).le)
              (Real.rpow_nonneg ENNReal.toReal_nonneg _) hM1_nn
  obtain ⟨hUp_zero, hUp_one, hUp_mono, hUp_hold⟩ :=
    hprim_props vp hvp_nn hvp_supp hvp_mem hvp_bd hvp_int
  obtain ⟨hUm_zero, hUm_one, hUm_mono, hUm_hold⟩ :=
    hprim_props vm hvm_nn hvm_supp hvm_mem hvm_bd hvm_int
  -- Build bounded continuous maps `F n : I01 →ᵇ ℝ × ℝ` and apply Arzelà–Ascoli
  have hUp_cont : ∀ n, Continuous (Up n) := fun n =>
    intervalIntegral.continuous_primitive (fun a b => (hvp_int n).intervalIntegrable) 0
  have hUm_cont : ∀ n, Continuous (Um n) := fun n =>
    intervalIntegral.continuous_primitive (fun a b => (hvm_int n).intervalIntegrable) 0
  let F : ℕ → BoundedContinuousFunction I01 (ℝ × ℝ) := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => (Up n x.1, Um n x.1),
        ((hUp_cont n).comp continuous_subtype_val).prodMk ((hUm_cont n).comp continuous_subtype_val)⟩
  have hF_range : ∀ n (x : I01), F n x ∈ Set.Icc (0 : ℝ) (M + 1) ×ˢ Set.Icc (0 : ℝ) (M + 1) := by
    intro n x
    have hUp0 : Up n 0 = 0 := hUp_zero n 0 le_rfl
    have hUm0 : Um n 0 = 0 := hUm_zero n 0 le_rfl
    have hUp1 : Up n 1 ≤ M + 1 := by
      have h : Up n 1 - Up n 0 ≤ (M + 1) * (1 - 0) ^ holderExp p := hUp_hold n 0 1 zero_le_one
      rw [hUp0, sub_zero, sub_zero, Real.one_rpow, mul_one] at h; exact h
    have hUm1 : Um n 1 ≤ M + 1 := by
      have h : Um n 1 - Um n 0 ≤ (M + 1) * (1 - 0) ^ holderExp p := hUm_hold n 0 1 zero_le_one
      rw [hUm0, sub_zero, sub_zero, Real.one_rpow, mul_one] at h; exact h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← hUp0]; exact hUp_mono n x.2.1
    · exact (hUp_mono n x.2.2).trans hUp1
    · rw [← hUm0]; exact hUm_mono n x.2.1
    · exact (hUm_mono n x.2.2).trans hUm1
  have hF_equi : Equicontinuous (fun (f : Set.range F) => (f.1 : I01 → ℝ × ℝ)) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    set α := holderExp p
    have hα : 0 < α := holderExp_pos hp
    set δ : ℝ := (ε / (M + 2)) ^ (1 / α)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by linarith)) _
    refine ⟨δ, hδ_pos, fun x hx ⟨_, ⟨n, rfl⟩⟩ => ?_⟩
    have hxd : |x.1 - x₀.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hx
    have hpow : |x.1 - x₀.1| ^ α < ε / (M + 2) := by
      have h1 : |x.1 - x₀.1| ^ α < δ ^ α := Real.rpow_lt_rpow (abs_nonneg _) hxd hα
      have h2 : δ ^ α = ε / (M + 2) := by
        dsimp only [δ]
        rw [← Real.rpow_mul (div_pos hε (by linarith)).le, one_div_mul_cancel hα.ne', Real.rpow_one]
      linarith
    have hbd_step : ∀ (U : ℝ → ℝ), Monotone U →
        (∀ a b, a ≤ b → U b - U a ≤ (M + 1) * (b - a) ^ α) → |U x.1 - U x₀.1| < ε := by
      intro U hmo hho
      have hle : |U x.1 - U x₀.1| ≤ (M + 1) * |x.1 - x₀.1| ^ α := by
        rcases le_total x₀.1 x.1 with hle' | hle'
        · rw [abs_of_nonneg (sub_nonneg.mpr (hmo hle')), abs_of_nonneg (sub_nonneg.mpr hle')]
          exact hho x₀.1 x.1 hle'
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmo hle')),
            abs_sub_comm x.1, abs_of_nonneg (sub_nonneg.mpr hle')]
          exact hho x.1 x₀.1 hle'
      have hlt' : (M + 1) * |x.1 - x₀.1| ^ α < (M + 2) * (ε / (M + 2)) := by
        calc (M + 1) * |x.1 - x₀.1| ^ α
            ≤ (M + 1) * (ε / (M + 2)) :=
              mul_le_mul_of_nonneg_left hpow.le hM1_nn
          _ < (M + 2) * (ε / (M + 2)) :=
              mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      rw [mul_div_cancel₀ ε (by linarith)] at hlt'
      linarith
    change dist (Up n x₀.1, Um n x₀.1) (Up n x.1, Um n x.1) < ε
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_sub_comm (Up n x₀.1),
      abs_sub_comm (Um n x₀.1)]
    exact ⟨hbd_step (Up n) (hUp_mono n) (hUp_hold n),
      hbd_step (Um n) (hUm_mono n) (hUm_hold n)⟩
  have hcomp : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli
      (Set.Icc (0 : ℝ) (M + 1) ×ˢ Set.Icc (0 : ℝ) (M + 1))
      (isCompact_Icc.prod isCompact_Icc)
      (Set.range F)
      (by rintro _ x ⟨n, rfl⟩; exact hF_range n x)
      hF_equi
  obtain ⟨Flim, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  -- Extend `Flim` flatly outside `[0, 1]`
  let Upos : ℝ → ℝ := fun x => (Flim (Set.projIcc 0 1 zero_le_one x)).1
  let Uneg : ℝ → ℝ := fun x => (Flim (Set.projIcc 0 1 zero_le_one x)).2
  have hUpos_cont : Continuous Upos :=
    continuous_fst.comp (Flim.continuous.comp continuous_projIcc)
  have hUneg_cont : Continuous Uneg :=
    continuous_snd.comp (Flim.continuous.comp continuous_projIcc)
  -- Uniform convergence on ALL of `ℝ` (since `Up n`, `Um n`, `Upos`, `Uneg` are constant outside `[0, 1]`)
  have hUp_proj : ∀ n x, Up n x = Up n (Set.projIcc 0 1 zero_le_one x).1 := by
    intro n x
    by_cases h0 : x ≤ 0
    · rw [Set.projIcc_of_le_left zero_le_one h0]; exact (hUp_zero n x h0).trans (hUp_zero n 0 le_rfl).symm
    · push Not at h0
      by_cases h1 : 1 ≤ x
      · rw [Set.projIcc_of_right_le zero_le_one h1]; exact hUp_one n x h1
      · push Not at h1
        rw [Set.projIcc_of_mem zero_le_one ⟨h0.le, h1.le⟩]
  have hUm_proj : ∀ n x, Um n x = Um n (Set.projIcc 0 1 zero_le_one x).1 := by
    intro n x
    by_cases h0 : x ≤ 0
    · rw [Set.projIcc_of_le_left zero_le_one h0]; exact (hUm_zero n x h0).trans (hUm_zero n 0 le_rfl).symm
    · push Not at h0
      by_cases h1 : 1 ≤ x
      · rw [Set.projIcc_of_right_le zero_le_one h1]; exact hUm_one n x h1
      · push Not at h1
        rw [Set.projIcc_of_mem zero_le_one ⟨h0.le, h1.le⟩]
  have hunif_all : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x : ℝ,
      |Up (φ k) x - Upos x| ≤ ε ∧ |Um (φ k) x - Uneg x| ≤ ε := by
    intro ε hε
    rw [Metric.tendsto_atTop] at hφ_tend
    obtain ⟨K, hK⟩ := hφ_tend ε hε
    refine ⟨K, fun k hk x => ?_⟩
    have hd : dist (F (φ k) (Set.projIcc 0 1 zero_le_one x))
        (Flim (Set.projIcc 0 1 zero_le_one x)) ≤ ε :=
      (BoundedContinuousFunction.dist_coe_le_dist _).trans (hK k hk).le
    rw [Prod.dist_eq, max_le_iff] at hd
    rw [hUp_proj (φ k) x, hUm_proj (φ k) x]
    exact ⟨by simpa [F, Upos, Real.dist_eq] using hd.1,
      by simpa [F, Uneg, Real.dist_eq] using hd.2⟩
  have hUpos_lim : ∀ x : ℝ, Tendsto (fun k => Up (φ k) x) atTop (𝓝 (Upos x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := hunif_all (ε / 2) (half_pos hε)
    exact ⟨K, fun k hk => lt_of_le_of_lt (by simpa [Real.dist_eq] using (hK k hk x).1) (half_lt_self hε)⟩
  have hUneg_lim : ∀ x : ℝ, Tendsto (fun k => Um (φ k) x) atTop (𝓝 (Uneg x)) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := hunif_all (ε / 2) (half_pos hε)
    exact ⟨K, fun k hk => lt_of_le_of_lt (by simpa [Real.dist_eq] using (hK k hk x).2) (half_lt_self hε)⟩
  have hUpos_mono : Monotone Upos := fun a b hab =>
    le_of_tendsto_of_tendsto (hUpos_lim a) (hUpos_lim b)
      (Eventually.of_forall fun k => hUp_mono (φ k) hab)
  have hUneg_mono : Monotone Uneg := fun a b hab =>
    le_of_tendsto_of_tendsto (hUneg_lim a) (hUneg_lim b)
      (Eventually.of_forall fun k => hUm_mono (φ k) hab)
  have hUpos_zero : ∀ x ≤ 0, Upos x = 0 := fun x hx =>
    tendsto_nhds_unique (hUpos_lim x)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k => (hUp_zero (φ k) x hx).symm)
  have hUneg_zero : ∀ x ≤ 0, Uneg x = 0 := fun x hx =>
    tendsto_nhds_unique (hUneg_lim x)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k => (hUm_zero (φ k) x hx).symm)
  have hUpos_one : ∀ x ≥ 1, Upos x = Upos 1 := fun x hx =>
    tendsto_nhds_unique (hUpos_lim x)
      ((hUpos_lim 1).congr fun k => (hUp_one (φ k) x hx).symm)
  have hUneg_one : ∀ x ≥ 1, Uneg x = Uneg 1 := fun x hx =>
    tendsto_nhds_unique (hUneg_lim x)
      ((hUneg_lim 1).congr fun k => (hUm_one (φ k) x hx).symm)
  -- Recover nonnegative densities `uPos`, `uNeg` via Stieltjes + Radon–Nikodym
  obtain ⟨uPos, huPos_meas, huPos_nn, huPos_supp, huPos_int, huPos_eq⟩ :=
    stieltjes_rn_of_limit hp hM1_nn (fun k => vp (φ k))
      (fun k => hvp_nn (φ k)) (fun k => hvp_supp (φ k))
      (fun k => hvp_mem (φ k)) (fun k => hvp_bd (φ k))
      Upos hUpos_cont hUpos_mono hUpos_zero hUpos_one hUpos_lim
  obtain ⟨uNeg, huNeg_meas, huNeg_nn, huNeg_supp, huNeg_int, huNeg_eq⟩ :=
    stieltjes_rn_of_limit hp hM1_nn (fun k => vm (φ k))
      (fun k => hvm_nn (φ k)) (fun k => hvm_supp (φ k))
      (fun k => hvm_mem (φ k)) (fun k => hvm_bd (φ k))
      Uneg hUneg_cont hUneg_mono hUneg_zero hUneg_one hUneg_lim
  let uLim : ℝ → ℝ := fun t => uPos t - uNeg t
  let U : ℝ → ℝ := fun x => Upos x - Uneg x
  let Un : ℕ → ℝ → ℝ := fun k x => ∫ t in (0 : ℝ)..x, v (φ k) t
  have huLim_meas : Measurable uLim := huPos_meas.sub huNeg_meas
  have huLim_int : Integrable uLim volume := huPos_int.sub huNeg_int
  have hU_eq : ∀ x : ℝ, U x = ∫ t in (0 : ℝ)..x, uLim t := fun x => by
    dsimp only [U, uLim]
    rw [huPos_eq x, huNeg_eq x,
      intervalIntegral.integral_sub (huPos_int.intervalIntegrable) (huNeg_int.intervalIntegrable)]
  have hUn_eq : ∀ k x, Un k x = Up (φ k) x - Um (φ k) x := fun k x => by
    dsimp only [Un, Up, Um]
    rw [← intervalIntegral.integral_sub ((hvp_int (φ k)).intervalIntegrable)
      ((hvm_int (φ k)).intervalIntegrable)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [vp, vm]
    rcases le_total (v (φ k) t) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  have hUn_unif : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x : ℝ, |Un k x - U x| ≤ ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := hunif_all (ε / 2) (half_pos hε)
    refine ⟨K, fun k hk x => ?_⟩
    rw [hUn_eq k x]
    dsimp only [U]
    have h1 := (hK k hk x).1
    have h2 := (hK k hk x).2
    have hsplit : (Up (φ k) x - Um (φ k) x) - (Upos x - Uneg x) =
        (Up (φ k) x - Upos x) - (Um (φ k) x - Uneg x) := by ring
    rw [hsplit]
    calc |(Up (φ k) x - Upos x) - (Um (φ k) x - Uneg x)|
        ≤ |Up (φ k) x - Upos x| + |Um (φ k) x - Uneg x| := abs_sub _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := add_halves ε
  -- Lebesgue differentiation: for a.e. `x ∈ I01`, `HasDerivAt U (uLim x) x`
  have hLDT : ∀ᵐ x ∂unitMeasure, HasDerivAt U (uLim x) x := by
    have h1 := (huLim_int.intervalIntegrable (a := 0) (b := 1)).ae_hasDerivAt_integral
    dsimp only [unitMeasure]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h1] with x hx hxI
    have hx' : x ∈ Set.uIcc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one]
    have h0' : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩
    have hd := hx hx' 0 h0'
    have heq : (fun y => ∫ t in (0 : ℝ)..y, uLim t) = U := funext fun y => (hU_eq y).symm
    rwa [heq] at hd
  -- Prove `eLpNorm uLim p unitMeasure ≤ ENNReal.ofReal (M + ε)` for every `ε > 0`
  have heLp_le_eps : ∀ ε > 0, eLpNorm uLim p unitMeasure ≤ ENNReal.ofReal (M + ε) := by
    intro ε hε
    have hMε_nn : 0 ≤ M + ε := by linarith
    obtain ⟨Nε, hNε⟩ := exists_nat_gt (1 / ε)
    have htail_bd : ∀ k ≥ Nε, (eLpNorm (v (φ k)) p unitMeasure).toReal ≤ M + ε := fun k hk => by
      rw [hv_eLp (φ k)]
      refine (hu_bd (φ k)).trans ?_
      have hφk : (Nε : ℝ) ≤ (φ k : ℝ) := by
        exact_mod_cast le_trans hk (hφ_mono.id_le k)
      have hinv : 1 / ((φ k : ℝ) + 1) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : 1 < ε * (Nε : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hNε
        nlinarith
      linarith
    by_cases htop : p = ⊤
    · subst htop
      rw [eLpNorm_exponent_top]
      refine eLpNormEssSup_le_of_ae_enorm_bound ?_
      filter_upwards [hLDT] with x hx
      -- Show `|U (x + h) - U x| ≤ (M + ε) * h` for all `h > 0`
      have hlip : ∀ h > 0, |U (x + h) - U x| ≤ (M + ε) * h := by
        intro h hh
        have htend : Tendsto (fun k => |Un k (x + h) - Un k x|) atTop (𝓝 |U (x + h) - U x|) := by
          have h1 : Tendsto (fun k => Un k (x + h)) atTop (𝓝 (U (x + h))) := by
            rw [Metric.tendsto_atTop]; intro δ hδ
            obtain ⟨K, hK⟩ := hUn_unif (δ / 2) (half_pos hδ)
            exact ⟨K, fun k hk => lt_of_le_of_lt (by simpa [Real.dist_eq] using hK k hk (x + h)) (half_lt_self hδ)⟩
          have h2 : Tendsto (fun k => Un k x) atTop (𝓝 (U x)) := by
            rw [Metric.tendsto_atTop]; intro δ hδ
            obtain ⟨K, hK⟩ := hUn_unif (δ / 2) (half_pos hδ)
            exact ⟨K, fun k hk => lt_of_le_of_lt (by simpa [Real.dist_eq] using hK k hk x) (half_lt_self hδ)⟩
          exact (h1.sub h2).abs
        refine le_of_tendsto htend ?_
        rw [eventually_atTop]
        refine ⟨Nε, fun k hk => ?_⟩
        have hdiff : Un k (x + h) - Un k x = ∫ t in Set.Ioc x (x + h), v (φ k) t := by
          rw [← intervalIntegral.integral_of_le (by linarith : x ≤ x + h)]
          have hvi : Integrable (v (φ k)) volume :=
            (integrable_indicator_iff measurableSet_Icc).mpr (memLp_integrableOn le_top (hv_mem (φ k)))
              |> fun hi => by
                have heq : I01.indicator (v (φ k)) = v (φ k) := by
                  ext t; by_cases ht : t ∈ I01 <;> simp [ht, hv_supp (φ k) t]
                rwa [heq] at hi
          linarith [intervalIntegral.integral_add_adjacent_intervals
            (hvi.intervalIntegrable (a := 0) (b := x))
            (hvi.intervalIntegrable (a := x) (b := x + h))]
        rw [hdiff]
        have habs : |∫ t in Set.Ioc x (x + h), v (φ k) t| ≤ ∫ t in Set.Ioc x (x + h) ∩ I01, |v (φ k) t| := by
          calc |∫ t in Set.Ioc x (x + h), v (φ k) t|
              ≤ ∫ t in Set.Ioc x (x + h), |v (φ k) t| := by
                simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun t => v (φ k) t) (μ := volume.restrict (Set.Ioc x (x + h)))
            _ = ∫ t in Set.Ioc x (x + h) ∩ I01, |v (φ k) t| := by
                have h1 : ∫ t in Set.Ioc x (x + h), |v (φ k) t| =
                    ∫ t in Set.Ioc x (x + h), I01.indicator (fun t => |v (φ k) t|) t := by
                  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
                  by_cases ht : t ∈ I01
                  · simp [ht]
                  · simp [ht, hv_supp (φ k) t ht]
                rw [h1, setIntegral_indicator measurableSet_Icc, Set.inter_comm]
        have hstep := setIntegral_abs_le_eLpNorm hp (hv_mem (φ k)) (s := Set.Ioc x (x + h) ∩ I01)
          (measurableSet_Ioc.inter measurableSet_Icc) Set.inter_subset_right
        simp only [holderExp, ↓reduceIte, Real.rpow_one] at hstep
        have hvol : (volume (Set.Ioc x (x + h) ∩ I01)).toReal ≤ h := by
          have h1 : volume (Set.Ioc x (x + h) ∩ I01) ≤ volume (Set.Ioc x (x + h)) :=
            measure_mono Set.inter_subset_left
          rw [Real.volume_Ioc, add_sub_cancel_left] at h1
          have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
          rwa [ENNReal.toReal_ofReal hh.le] at htr
        calc |∫ t in Set.Ioc x (x + h), v (φ k) t|
            ≤ ∫ t in Set.Ioc x (x + h) ∩ I01, |v (φ k) t| := habs
          _ ≤ (eLpNorm (v (φ k)) ⊤ unitMeasure).toReal * (volume (Set.Ioc x (x + h) ∩ I01)).toReal := hstep
          _ ≤ (M + ε) * h := mul_le_mul (htail_bd k hk) hvol ENNReal.toReal_nonneg hMε_nn
      -- Pass `h = 1/(n+1) → 0` using `HasDerivAt U (uLim x) x`
      have hseq_tend : Tendsto (fun n : ℕ => |(U (x + 1 / ((n : ℝ) + 1)) - U x) / (1 / ((n : ℝ) + 1))|)
          atTop (𝓝 |uLim x|) := by
        have harg : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] x) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun n => ne_of_gt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])⟩
          have ht0 : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          simpa only [add_zero] using ht0
        have hsl := (hasDerivAt_iff_tendsto_slope.mp hx).comp harg
        have hsl' : Tendsto (fun n : ℕ => (U (x + 1 / ((n : ℝ) + 1)) - U x) / (1 / ((n : ℝ) + 1)))
            atTop (𝓝 (uLim x)) := hsl.congr fun n => by
          simp [slope_def_field]
        exact hsl'.abs
      have hu_le : |uLim x| ≤ M + ε := by
        refine le_of_tendsto hseq_tend (Eventually.of_forall fun n => ?_)
        have hh : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
        exact hlip _ hh
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hu_le
    · -- Case `1 < p < ⊤`: Tonelli shift-average + Fatou!
      set q : ℝ := p.toReal
      have hq_gt : (1 : ℝ) < q := by
        have := ENNReal.toReal_strict_mono htop hp
        simpa [q] using this
      have hq_pos : 0 < q := by linarith
      have hp_ne0 : p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp)
      rw [eLpNorm_eq_eLpNorm' hp_ne0 htop, eLpNorm'_eq_lintegral_enorm]
      -- Equivalent to `∫⁻ x in I01, ‖uLim x‖ₑ ^ q ≤ (ENNReal.ofReal (M + ε)) ^ q`
      suffices hint_le : ∫⁻ x in I01, ‖uLim x‖ₑ ^ q ≤ ENNReal.ofReal (M + ε) ^ q by
        calc (∫⁻ x in I01, ‖uLim x‖ₑ ^ q) ^ (1 / q)
            ≤ (ENNReal.ofReal (M + ε) ^ q) ^ (1 / q) :=
              ENNReal.rpow_le_rpow hint_le (by positivity)
          _ = ENNReal.ofReal (M + ε) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
      -- Step A: for every `h > 0`, `∫⁻ x in I01, ‖(U (x + h) - U x) / h‖ₑ ^ q ≤ (ENNReal.ofReal (M + ε)) ^ q`
      have hshift_U : ∀ h > 0,
          ∫⁻ x in I01, ‖(U (x + h) - U x) / h‖ₑ ^ q ≤ ENNReal.ofReal (M + ε) ^ q := by
        intro h hh
        -- First prove the bound for `Un k` (`k ≥ Nε`) via Hölder + Tonelli
        have hshift_Un : ∀ k ≥ Nε,
            ∫⁻ x in I01, ‖(Un k (x + h) - Un k x) / h‖ₑ ^ q ≤ ENNReal.ofReal (M + ε) ^ q := by
          intro k hk
          have hvi : Integrable (v (φ k)) volume := by
            have h1 := (integrable_indicator_iff measurableSet_Icc).mpr
              (memLp_integrableOn hp.le (hv_mem (φ k)))
            have heq : I01.indicator (v (φ k)) = v (φ k) := by
              ext t; by_cases ht : t ∈ I01 <;> simp [ht, hv_supp (φ k) t]
            rwa [heq] at h1
          have hpt : ∀ x : ℝ, ‖(Un k (x + h) - Un k x) / h‖ₑ ^ q ≤
              (ENNReal.ofReal h)⁻¹ * ∫⁻ s in Set.Ioc 0 h, ‖v (φ k) (x + s)‖ₑ ^ q := by
            intro x
            have hdiff : Un k (x + h) - Un k x = ∫ t in Set.Ioc x (x + h), v (φ k) t := by
              rw [← intervalIntegral.integral_of_le (by linarith : x ≤ x + h)]
              linarith [intervalIntegral.integral_add_adjacent_intervals
                (hvi.intervalIntegrable (a := 0) (b := x))
                (hvi.intervalIntegrable (a := x) (b := x + h))]
            have hvol_h : volume (Set.Ioc x (x + h)) = ENNReal.ofReal h := by
              rw [Real.volume_Ioc, add_sub_cancel_left]
            have h1 : ‖Un k (x + h) - Un k x‖ₑ ≤
                eLpNorm' (v (φ k)) 1 (volume.restrict (Set.Ioc x (x + h))) := by
              rw [hdiff, eLpNorm'_eq_lintegral_enorm]
              simp only [ENNReal.rpow_one, one_div, inv_one]
              exact enorm_integral_le_lintegral_enorm _
            have h2 : eLpNorm' (v (φ k)) 1 (volume.restrict (Set.Ioc x (x + h))) ≤
                eLpNorm' (v (φ k)) q (volume.restrict (Set.Ioc x (x + h))) *
                  (ENNReal.ofReal h) ^ (1 - 1 / q) := by
              have := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ zero_lt_one hq_gt.le
                ((hv_meas (φ k)).aestronglyMeasurable) (μ := volume.restrict (Set.Ioc x (x + h)))
              simpa [Measure.restrict_apply_univ, hvol_h] using this
            have h3 : ‖Un k (x + h) - Un k x‖ₑ ^ q ≤
                (∫⁻ t in Set.Ioc x (x + h), ‖v (φ k) t‖ₑ ^ q) * (ENNReal.ofReal h) ^ (q - 1) := by
              calc ‖Un k (x + h) - Un k x‖ₑ ^ q
                  ≤ (eLpNorm' (v (φ k)) q (volume.restrict (Set.Ioc x (x + h))) *
                      (ENNReal.ofReal h) ^ (1 - 1 / q)) ^ q :=
                    ENNReal.rpow_le_rpow (h1.trans h2) hq_pos.le
                _ = (eLpNorm' (v (φ k)) q (volume.restrict (Set.Ioc x (x + h)))) ^ q *
                      ((ENNReal.ofReal h) ^ (1 - 1 / q)) ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
                _ = (∫⁻ t in Set.Ioc x (x + h), ‖v (φ k) t‖ₑ ^ q) * (ENNReal.ofReal h) ^ (q - 1) := by
                    rw [eLpNorm'_eq_lintegral_enorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
                      ENNReal.rpow_one, ← ENNReal.rpow_mul]
                    congr 2; field_simp [hq_pos.ne']
            have hshift_s : ∫⁻ t in Set.Ioc x (x + h), ‖v (φ k) t‖ₑ ^ q =
                ∫⁻ s in Set.Ioc 0 h, ‖v (φ k) (x + s)‖ₑ ^ q := by
              have himg : (fun s => x + s) '' Set.Ioc 0 h = Set.Ioc x (x + h) := by
                ext t; simp only [Set.mem_image, Set.mem_Ioc]
                constructor
                · rintro ⟨s, ⟨hs0, hsh⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
                · intro ⟨htx, htxh⟩; exact ⟨t - x, ⟨by linarith, by linarith⟩, by ring⟩
              rw [← himg, ← (measurePreserving_add_left volume x).setLIntegral_comp_emb
                (measurableEmbedding_addLeft x)]
            have hdiv_enorm : ‖(Un k (x + h) - Un k x) / h‖ₑ ^ q =
                ‖Un k (x + h) - Un k x‖ₑ ^ q * (ENNReal.ofReal h) ^ (-q) := by
              rw [Real.enorm_eq_ofReal_abs, abs_div, abs_of_pos hh,
                ENNReal.ofReal_div_of_pos hh, div_eq_mul_inv,
                ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
                ← Real.enorm_eq_ofReal_abs, ENNReal.rpow_neg, ENNReal.inv_rpow]
            rw [hdiv_enorm, ← hshift_s]
            calc ‖Un k (x + h) - Un k x‖ₑ ^ q * (ENNReal.ofReal h) ^ (-q)
                ≤ ((∫⁻ t in Set.Ioc x (x + h), ‖v (φ k) t‖ₑ ^ q) * (ENNReal.ofReal h) ^ (q - 1)) *
                    (ENNReal.ofReal h) ^ (-q) := by gcongr
              _ = (∫⁻ t in Set.Ioc x (x + h), ‖v (φ k) t‖ₑ ^ q) *
                    ((ENNReal.ofReal h) ^ (q - 1) * (ENNReal.ofReal h) ^ (-q)) := mul_assoc _ _ _
              _ = (ENNReal.ofReal h)⁻¹ * ∫⁻ t in Set.Ioc x (x + h), ‖v (φ k) t‖ₑ ^ q := by
                    rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top]
                    have hexp : q - 1 + -q = (-1 : ℝ) := by ring
                    rw [hexp, ENNReal.rpow_neg_one, mul_comm]
          have hmeas_prod : AEMeasurable (Function.uncurry fun x s => ‖v (φ k) (x + s)‖ₑ ^ q)
              ((volume.restrict I01).prod (volume.restrict (Set.Ioc 0 h))) :=
            (((hv_meas (φ k)).comp continuous_add.measurable).enorm.pow_const q).aemeasurable
          calc ∫⁻ x in I01, ‖(Un k (x + h) - Un k x) / h‖ₑ ^ q
              ≤ ∫⁻ x in I01, (ENNReal.ofReal h)⁻¹ *
                  ∫⁻ s in Set.Ioc 0 h, ‖v (φ k) (x + s)‖ₑ ^ q :=
                lintegral_mono hpt
            _ = (ENNReal.ofReal h)⁻¹ *
                  ∫⁻ x in I01, ∫⁻ s in Set.Ioc 0 h, ‖v (φ k) (x + s)‖ₑ ^ q :=
                lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hh).ne')
            _ = (ENNReal.ofReal h)⁻¹ *
                  ∫⁻ s in Set.Ioc 0 h, ∫⁻ x in I01, ‖v (φ k) (x + s)‖ₑ ^ q := by
                rw [lintegral_lintegral_swap hmeas_prod]
            _ ≤ (ENNReal.ofReal h)⁻¹ *
                  ∫⁻ _s in Set.Ioc 0 h, ∫⁻ t, ‖v (φ k) t‖ₑ ^ q := by
                refine mul_le_mul_right (lintegral_mono fun s => ?_) _
                calc ∫⁻ x in I01, ‖v (φ k) (x + s)‖ₑ ^ q
                    ≤ ∫⁻ x, ‖v (φ k) (x + s)‖ₑ ^ q := setLIntegral_le_lintegral I01 _
                  _ = ∫⁻ t, ‖v (φ k) t‖ₑ ^ q := by simpa using lintegral_add_right_eq_self (μ := volume) (fun t => ‖v (φ k) t‖ₑ ^ q) s
            _ = ∫⁻ t, ‖v (φ k) t‖ₑ ^ q := by
                rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm _ (ENNReal.ofReal h),
                  ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top,
                  one_mul]
            _ = ∫⁻ t in I01, ‖v (φ k) t‖ₑ ^ q := by
                have hsupp_en : ∫⁻ t, ‖v (φ k) t‖ₑ ^ q =
                    ∫⁻ t, I01.indicator (fun t => ‖v (φ k) t‖ₑ ^ q) t := by
                  refine lintegral_congr fun t => ?_
                  by_cases ht : t ∈ I01
                  · simp [ht]
                  · simp [ht, hv_supp (φ k) t ht, ENNReal.zero_rpow_of_pos hq_pos]
                rw [hsupp_en, lintegral_indicator measurableSet_Icc]
            _ ≤ ENNReal.ofReal (M + ε) ^ q := by
                have hle : eLpNorm (v (φ k)) p unitMeasure ≤ ENNReal.ofReal (M + ε) := by
                  have htr := htail_bd k hk
                  have hne := (hv_mem (φ k)).eLpNorm_ne_top
                  rw [← ENNReal.ofReal_toReal hne]
                  exact ENNReal.ofReal_le_ofReal htr
                rw [eLpNorm_eq_eLpNorm' hp_ne0 htop, eLpNorm'_eq_lintegral_enorm] at hle
                have hpow := ENNReal.rpow_le_rpow hle hq_pos.le
                rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hpow
        -- Pass `k → ∞` for fixed `h > 0` by Fatou's lemma!
        have hfatou_k : ∫⁻ x in I01, ‖(U (x + h) - U x) / h‖ₑ ^ q ≤
            Filter.liminf (fun k => ∫⁻ x in I01, ‖(Un k (x + h) - Un k x) / h‖ₑ ^ q) atTop := by
          have hae_lim : ∀ x : ℝ,
              Tendsto (fun k => ‖(Un k (x + h) - Un k x) / h‖ₑ ^ q) atTop
                (𝓝 (‖(U (x + h) - U x) / h‖ₑ ^ q)) := by
            intro x
            have h1 : Tendsto (fun k => Un k (x + h)) atTop (𝓝 (U (x + h))) := by
              rw [Metric.tendsto_atTop]; intro δ hδ
              obtain ⟨K, hK⟩ := hUn_unif (δ / 2) (half_pos hδ)
              exact ⟨K, fun k hk => lt_of_le_of_lt (by simpa [Real.dist_eq] using hK k hk (x + h)) (half_lt_self hδ)⟩
            have h2 : Tendsto (fun k => Un k x) atTop (𝓝 (U x)) := by
              rw [Metric.tendsto_atTop]; intro δ hδ
              obtain ⟨K, hK⟩ := hUn_unif (δ / 2) (half_pos hδ)
              exact ⟨K, fun k hk => lt_of_le_of_lt (by simpa [Real.dist_eq] using hK k hk x) (half_lt_self hδ)⟩
            have hdiv := ((h1.sub h2).div_const h).enorm
            exact (ENNReal.continuous_rpow_const.tendsto _).comp hdiv
          calc ∫⁻ x in I01, ‖(U (x + h) - U x) / h‖ₑ ^ q
              = ∫⁻ x in I01,
                  Filter.liminf (fun k => ‖(Un k (x + h) - Un k x) / h‖ₑ ^ q) atTop := by
                refine lintegral_congr fun x => (hae_lim x).liminf_eq.symm
            _ ≤ Filter.liminf (fun k => ∫⁻ x in I01, ‖(Un k (x + h) - Un k x) / h‖ₑ ^ q) atTop := by
                refine lintegral_liminf_le' fun k => ?_
                have hUnc : Continuous (Un k) := by
                  have hvi : Integrable (v (φ k)) volume := by
                    have h1 := (integrable_indicator_iff measurableSet_Icc).mpr
                      (memLp_integrableOn hp.le (hv_mem (φ k)))
                    have heq : I01.indicator (v (φ k)) = v (φ k) := by
                      ext t; by_cases ht : t ∈ I01 <;> simp [ht, hv_supp (φ k) t]
                    rwa [heq] at h1
                  exact intervalIntegral.continuous_primitive (fun a b => hvi.intervalIntegrable) 0
                exact ((((hUnc.comp (continuous_id.add continuous_const)).sub hUnc).div_const h).measurable.enorm.pow_const q).aemeasurable
        exact hfatou_k.trans (Filter.liminf_le_of_frequently_le'
          (Eventually.frequently (eventually_atTop.mpr ⟨Nε, hshift_Un⟩)))
      -- Step B: Let `h_n = 1 / (n + 1) → 0` and apply Fatou again using `hLDT`!
      have hU_cont : Continuous U := hUpos_cont.sub hUneg_cont
      have hfatou_n : ∫⁻ x in I01, ‖uLim x‖ₑ ^ q ≤
          Filter.liminf (fun n : ℕ =>
            ∫⁻ x in I01, ‖(U (x + 1 / ((n : ℝ) + 1)) - U x) / (1 / ((n : ℝ) + 1))‖ₑ ^ q) atTop := by
        have hae_eq : (fun x => ‖uLim x‖ₑ ^ q) =ᵐ[volume.restrict I01]
            (fun x => Filter.liminf (fun n : ℕ =>
              ‖(U (x + 1 / ((n : ℝ) + 1)) - U x) / (1 / ((n : ℝ) + 1))‖ₑ ^ q) atTop) := by
          filter_upwards [hLDT] with x hx
          have harg : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] x) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Eventually.of_forall fun n => ne_of_gt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])⟩
            have ht0 : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x + 0)) :=
              tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            simpa only [add_zero] using ht0
          have hsl : Tendsto (fun n : ℕ => (U (x + 1 / ((n : ℝ) + 1)) - U x) / (1 / ((n : ℝ) + 1)))
              atTop (𝓝 (uLim x)) :=
            ((hasDerivAt_iff_tendsto_slope.mp hx).comp harg).congr fun n => by simp [slope_def_field]
          have ht := ((ENNReal.continuous_rpow_const (y := q)).tendsto ‖uLim x‖ₑ).comp hsl.enorm
          exact ht.liminf_eq.symm
        rw [lintegral_congr_ae hae_eq]
        refine lintegral_liminf_le' fun n => ?_
        exact ((((hU_cont.comp (continuous_id.add continuous_const)).sub hU_cont).div_const _).measurable.enorm.pow_const q).aemeasurable
      exact hfatou_n.trans (Filter.liminf_le_of_frequently_le'
        (Eventually.frequently (Eventually.of_forall fun n => hshift_U _ (by positivity))))
  -- Pass `ε → 0⁺` to conclude `eLpNorm uLim p unitMeasure ≤ ENNReal.ofReal M`
  have heLp_le_M : eLpNorm uLim p unitMeasure ≤ ENNReal.ofReal M := by
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (M + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal (M + 0))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall fun n => heLp_le_eps _ (by positivity))
  have huLim_mem : MemLp uLim p unitMeasure :=
    ⟨huLim_meas.aestronglyMeasurable, lt_of_le_of_lt heLp_le_M ENNReal.ofReal_lt_top⟩
  have huLim_bd : (eLpNorm uLim p unitMeasure).toReal ≤ M := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le_M
    rwa [ENNReal.toReal_ofReal hM] at this
  refine ⟨φ, uLim, hφ_mono, huLim_mem, huLim_bd, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := hUn_unif ε hε
  refine ⟨K, fun k hk x hx => ?_⟩
  have h1 := hK k hk x
  dsimp only [Un] at h1
  rwa [hv_int_eq (φ k) x hx, hU_eq x] at h1


/-! ### Section 5: Fubini IBP, Weak-to-Uniform Volterra Limit, and Main Theorem -/

/-- Fubini integration by parts for `r ∈ L¹(I01)` and continuous `z` on `I01`:
`∫_0^x r(s) (∫_0^s z(t) dt) ds = (∫_0^x r) (∫_0^x z) - ∫_0^x (∫_0^t r(s) ds) z(t) dt`. -/
lemma ibp_volterra {r z : ℝ → ℝ}
    (hr : IntegrableOn r I01 volume) (hz : ContinuousOn z I01)
    {x : ℝ} (hx : x ∈ I01) :
    ∫ s in (0 : ℝ)..x, r s * (∫ t in (0 : ℝ)..s, z t) =
      (∫ s in (0 : ℝ)..x, r s) * (∫ t in (0 : ℝ)..x, z t) -
      ∫ t in (0 : ℝ)..x, (∫ s in (0 : ℝ)..t, r s) * z t := by
  let μx : Measure ℝ := volume.restrict (Set.Ioc 0 x)
  have hsub_x : Set.Ioc 0 x ⊆ I01 := fun t ht => ⟨ht.1.le, le_trans ht.2 hx.2⟩
  have hr_x : Integrable r μx := hr.mono_set hsub_x
  have hz_x : Integrable z μx := hz.integrableOn_Icc.mono_set hsub_x
  let tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have htri_meas : MeasurableSet tri := (isClosed_le continuous_fst continuous_snd).measurableSet
  let F : ℝ → ℝ → ℝ := fun s t => if s ≤ t then r s * z t else 0
  have hF_ind : Function.uncurry F = tri.indicator (fun p : ℝ × ℝ => r p.1 * z p.2) := by
    ext ⟨s, t⟩
    by_cases hst : s ≤ t <;> simp [F, tri, hst]
  have hprod_int : Integrable (fun p : ℝ × ℝ => |r p.1| * |z p.2|) (μx.prod μx) :=
    hr_x.abs.mul_prod hz_x.abs
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μx.prod μx) := by
    rw [hF_ind]
    exact ((hr_x.aestronglyMeasurable.comp_fst).mul
      (hz_x.aestronglyMeasurable.comp_snd)).indicator htri_meas
  have hF_int : Integrable (Function.uncurry F) (μx.prod μx) := by
    refine hprod_int.mono' hF_meas (ae_of_all _ fun ⟨s, t⟩ => ?_)
    dsimp only [Function.uncurry, F]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
    · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap hF_int
  -- Evaluate the RHS `∫ t ∂μx, ∫ s ∂μx, F s t`
  have hRHS : (∫ t, ∫ s, F s t ∂μx ∂μx) =
      ∫ t in (0 : ℝ)..x, (∫ s in (0 : ℝ)..t, r s) * z t := by
    rw [intervalIntegral.integral_of_le hx.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have hinner : (∫ s, F s t ∂μx) = ∫ s in Set.Ioc 0 x, (Set.Iic t).indicator (fun s => r s * z t) s := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      dsimp only [F]
      by_cases hst : s ≤ t <;> simp [hst]
    rw [hinner, setIntegral_indicator measurableSet_Iic]
    have hinter : Set.Ioc 0 x ∩ Set.Iic t = Set.Ioc 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun ⟨⟨h0, _⟩, hst⟩ => ⟨h0, hst⟩, fun ⟨h0, hst⟩ => ⟨⟨h0, le_trans hst ht.2⟩, hst⟩⟩
    rw [hinter, integral_mul_const, intervalIntegral.integral_of_le ht.1.le]
  -- Evaluate the LHS `∫ s ∂μx, ∫ t ∂μx, F s t`
  have hLHS : (∫ s, ∫ t, F s t ∂μx ∂μx) =
      (∫ s in (0 : ℝ)..x, r s) * (∫ t in (0 : ℝ)..x, z t) -
      ∫ s in (0 : ℝ)..x, r s * (∫ t in (0 : ℝ)..s, z t) := by
    have hpt : ∀ s ∈ Set.Ioc 0 x, (∫ t, F s t ∂μx) =
        r s * (∫ t in (0 : ℝ)..x, z t) - r s * (∫ t in (0 : ℝ)..s, z t) := by
      intro s hs
      have hinner : (∫ t, F s t ∂μx) =
          ∫ t in Set.Ioc 0 x, (Set.Ici s).indicator (fun t => r s * z t) t := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        dsimp only [F]
        by_cases hst : s ≤ t <;> simp [hst]
      rw [hinner, setIntegral_indicator measurableSet_Ici]
      have hinter : Set.Ioc 0 x ∩ Set.Ici s = Set.Icc s x := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, htx⟩, hst⟩ => ⟨hst, htx⟩, fun ⟨hst, htx⟩ => ⟨⟨lt_of_lt_of_le hs.1 hst, htx⟩, hst⟩⟩
      rw [hinter, integral_Icc_eq_integral_Ioc, integral_const_mul,
        ← intervalIntegral.integral_of_le hs.2]
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hz.mono (by rw [Set.uIcc_of_le hs.1.le]; exact fun t ht => ⟨ht.1, le_trans ht.2 (le_trans hs.2 hx.2)⟩)).intervalIntegrable)
        ((hz.mono (by rw [Set.uIcc_of_le hs.2]; exact fun t ht => ⟨le_trans hs.1.le ht.1, le_trans ht.2 hx.2⟩)).intervalIntegrable)
      have hsub : ∫ t in s..x, z t = (∫ t in (0 : ℝ)..x, z t) - ∫ t in (0 : ℝ)..s, z t := by linarith
      rw [hsub]; ring
    have hstep1 : (∫ s, ∫ t, F s t ∂μx ∂μx) =
        ∫ s in Set.Ioc 0 x, (r s * (∫ t in (0 : ℝ)..x, z t) - r s * (∫ t in (0 : ℝ)..s, z t)) :=
      setIntegral_congr_fun measurableSet_Ioc hpt
    rw [hstep1]
    have hcont_y : ContinuousOn (fun s => ∫ t in (0 : ℝ)..s, z t) I01 := by
      have hi : IntegrableOn z (Set.uIcc 0 1) volume := by
        simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using hz.integrableOn_Icc
      simpa [I01, Set.uIcc_of_le (zero_le_one' ℝ)] using
        intervalIntegral.continuousOn_primitive_interval (μ := volume) hi
    have hint1 : IntegrableOn (fun s => r s * (∫ t in (0 : ℝ)..x, z t)) (Set.Ioc 0 x) volume :=
      (hr.mono_set hsub_x).mul_const _
    have hint2 : IntegrableOn (fun s => r s * (∫ t in (0 : ℝ)..s, z t)) (Set.Ioc 0 x) volume :=
      (integrableOn_mul_continuousOn hr hcont_y).mono_set hsub_x
    rw [integral_sub hint1 hint2, integral_mul_const,
      ← intervalIntegral.integral_of_le hx.1, ← intervalIntegral.integral_of_le hx.1]
  linarith

/-- Weak-to-uniform preservation of the `m`-th Dirichlet eigenvalue:
if `r k` are uniformly bounded in `L^p(I01)` (`1 < p ≤ ∞`), their primitives converge uniformly on `I01`
to those of `q ∈ L^p(I01)`, and `IsNthDirichletEigenvalue (r k) m lam` for all `k`, then
`IsNthDirichletEigenvalue q m lam`. -/
lemma isNthDirichletEigenvalue_of_primitive_tendsto {p : ℝ≥0∞} (hp : 1 < p)
    {m : ℕ} (hm : 0 < m) (lam : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (r : ℕ → ℝ → ℝ) (q : ℝ → ℝ)
    (hr_mem : ∀ k, MemLp (r k) p unitMeasure)
    (hr_bd : ∀ k, (eLpNorm (r k) p unitMeasure).toReal ≤ B)
    (hq_mem : MemLp q p unitMeasure)
    (hprim : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ I01,
      |(∫ t in (0 : ℝ)..x, r k t) - ∫ t in (0 : ℝ)..x, q t| ≤ ε)
    (heig : ∀ k, IsNthDirichletEigenvalue (r k) m lam) :
    IsNthDirichletEigenvalue q m lam := by
  have hr_int : ∀ k, IntegrableOn (r k) I01 volume := fun k => memLp_integrableOn hp.le (hr_mem k)
  have hq_int : IntegrableOn q I01 volume := memLp_integrableOn hp.le hq_mem
  let yk : ℕ → ℝ → ℝ := fun k => slY (r k) (hr_int k) lam
  let zk : ℕ → ℝ → ℝ := fun k => slZ (r k) (hr_int k) lam
  let Qk : ℕ → ℝ → ℝ := fun k x => ∫ t in (0 : ℝ)..x, r k t
  let Q : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, q t
  -- Step 1: Uniform bound on `(yk k, zk k)` using one uniform step count `N > 0`
  have hstep_unif : ∃ N : ℕ, 0 < N ∧ ∀ k, ∀ j < N,
      ∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), slL (r k) lam t ≤ 1 / 2 := by
    set α := holderExp p
    have hα : 0 < α := holderExp_pos hp
    have htend : Tendsto (fun n : ℕ =>
        (1 + |lam|) * (1 / ((n : ℝ) + 1)) + B * (1 / ((n : ℝ) + 1)) ^ α) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hrp : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) :=
        (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hdiv
      rw [Real.zero_rpow hα.ne'] at hrp
      have h1 := (hdiv.const_mul (1 + |lam|)).add (hrp.const_mul B)
      simpa using h1
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N₀, hN₀⟩ := htend (1 / 2) (by norm_num)
    refine ⟨N₀ + 1, Nat.succ_pos N₀, fun k j hj => ?_⟩
    set N : ℕ := N₀ + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    set a : ℝ := (j : ℝ) / N
    set b : ℝ := ((j + 1 : ℕ) : ℝ) / N
    have ha : a ∈ I01 := ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hj.le)⟩
    have hb : b ∈ I01 := ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hj)⟩
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hN_pos.le
    have hba : b - a = 1 / (N : ℝ) := by dsimp only [a, b]; push_cast; ring
    have htri : ∫ t in a..b, slL (r k) lam t ≤
        (∫ _t in a..b, (1 + |lam|)) + ∫ t in a..b, |r k t| := by
      rw [← intervalIntegral.integral_add (continuousOn_const.intervalIntegrable)
        (integrableOn_intervalIntegrable (hr_int k).abs ha hb)]
      refine intervalIntegral.integral_mono_on hab
        (integrableOn_intervalIntegrable (slL_integrableOn (hr_int k) lam) ha hb)
        ((continuousOn_const.intervalIntegrable).add
          (integrableOn_intervalIntegrable (hr_int k).abs ha hb)) fun t _ => ?_
      dsimp only [slL]
      linarith [abs_sub (r k t) lam]
    have hconst : ∫ _t in a..b, (1 + |lam|) = (1 + |lam|) * (1 / (N : ℝ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hba, mul_comm]
    have hr_le : ∫ t in a..b, |r k t| ≤ B * (1 / (N : ℝ)) ^ α := by
      have h1 := intervalIntegral_abs_le_eLpNorm hp (hr_mem k) ha hb hab
      rw [hba] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hr_bd k) (Real.rpow_nonneg (by positivity) _))
    have hsmall := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
    have hN_eq : (N : ℝ) = (N₀ : ℝ) + 1 := by exact_mod_cast rfl
    rw [hN_eq] at hconst hr_le
    linarith
  obtain ⟨N, hN_pos, hN⟩ := hstep_unif
  set C : ℝ := 2 * ((2 : ℝ) ^ N - 1) + 1
  have hC_pos : 0 < C := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num); linarith
  have hYZ_bd : ∀ k, ∀ x ∈ I01, |yk k x| ≤ C ∧ |zk k x| ≤ C := by
    intro k
    have hstab := volterra_stability (L := slL (r k) lam)
      (F₁ := slF (r k) lam) (F₂ := fun _ _ => ((0 : ℝ), (0 : ℝ)))
      (slL_integrableOn (hr_int k) lam) (fun t _ => slL_nonneg (r k) lam t)
      (fun t _ u v => slF_lip (r k) lam t u v) hN_pos (hN k)
      (slSol_continuous (hr_int k) lam).continuousOn continuousOn_const
      (slF_integrableOn (hr_int k) lam (slSol_continuous (hr_int k) lam).continuousOn)
      (slF_integrableOn (hr_int k) lam continuousOn_const)
      (continuousOn_const.integrableOn_Icc)
      (slSol_eq (hr_int k) lam)
      (fun x _ => by
        change ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) + ∫ _t in (0 : ℝ)..x, (0 : ℝ × ℝ)
        simp)
      zero_le_one
      (by
        have hconst : ∀ t ∈ I01, ‖slF (r k) lam t (0, 1) - (0, 0)‖ = 1 := fun t _ => by
          simp [slF, Prod.norm_def]
        rw [setIntegral_congr_fun measurableSet_Icc hconst]
        simp)
    intro x hx
    have h1 := hstab x hx
    rw [mul_one, Prod.norm_def, max_le_iff] at h1
    change ‖yk k x - 0‖ ≤ _ ∧ ‖zk k x - 1‖ ≤ _ at h1
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have hz_le : |zk k x| ≤ 2 * ((2 : ℝ) ^ N - 1) + 1 := by
      have := abs_sub_abs_le_abs_sub (zk k x) 1
      rw [abs_one] at this; linarith [h1.2]
    exact ⟨by linarith [h1.1], hz_le⟩
  -- Step 2: Uniform equicontinuity of `(yk k, zk k)` on `I01` + Arzelà–Ascoli
  let G : ℕ → BoundedContinuousFunction I01 (ℝ × ℝ) := fun k =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => (yk k x.1, zk k x.1),
        ((slY_continuous (hr_int k) lam).comp continuous_subtype_val).prodMk
          ((slZ_continuous (hr_int k) lam).comp continuous_subtype_val)⟩
  have hG_range : ∀ k (x : I01), G k x ∈ Set.Icc (-C) C ×ˢ Set.Icc (-C) C := fun k x => by
    have h := hYZ_bd k x.1 x.2
    exact ⟨abs_le.mp h.1, abs_le.mp h.2⟩
  have hG_equi : Equicontinuous (fun (f : Set.range G) => (f.1 : I01 → ℝ × ℝ)) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    set α := holderExp p
    have hα : 0 < α := holderExp_pos hp
    set K₁ : ℝ := C * (1 + |lam| + B) + 1
    have hK₁_pos : 0 < K₁ := by positivity
    set δ : ℝ := min 1 ((ε / K₁) ^ (1 / α))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε hK₁_pos) _)
    refine ⟨δ, hδ_pos, fun x hx ⟨_, ⟨k, rfl⟩⟩ => ?_⟩
    have hxd : |x.1 - x₀.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hx
    have hxd_le1 : |x.1 - x₀.1| ≤ 1 := (hxd.trans_le (min_le_left _ _)).le
    have hpow_lt : |x.1 - x₀.1| ^ α < ε / K₁ := by
      have h1 : |x.1 - x₀.1| < (ε / K₁) ^ (1 / α) := hxd.trans_le (min_le_right _ _)
      have h2 := Real.rpow_lt_rpow (abs_nonneg _) h1 hα
      rwa [← Real.rpow_mul (div_pos hε hK₁_pos).le, one_div_mul_cancel hα.ne', Real.rpow_one] at h2
    have hlin_le_pow : |x.1 - x₀.1| ≤ |x.1 - x₀.1| ^ α := by
      rcases eq_or_lt_of_le (abs_nonneg (x.1 - x₀.1)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hα.ne']
      · calc |x.1 - x₀.1| = |x.1 - x₀.1| ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ |x.1 - x₀.1| ^ α := Real.rpow_le_rpow_of_exponent_ge hpos hxd_le1 (holderExp_le_one hp)
    have hY_diff : ∀ a b : ℝ, a ∈ I01 → b ∈ I01 → a ≤ b → |yk k b - yk k a| ≤ C * (b - a) := by
      intro a b ha hb hab
      have heq : yk k b - yk k a = ∫ t in a..b, zk k t := by
        dsimp only [yk, zk]
        rw [(slYZ_eq (hr_int k) lam b hb).1, (slYZ_eq (hr_int k) lam a ha).1]
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((slZ_continuous (hr_int k) lam).intervalIntegrable 0 a)
          ((slZ_continuous (hr_int k) lam).intervalIntegrable a b)
        linarith
      rw [heq]
      have hni : |∫ t in a..b, zk k t| ≤ ∫ t in a..b, |zk k t| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := zk k) hab
      calc |∫ t in a..b, zk k t| ≤ ∫ t in a..b, |zk k t| := hni
        _ ≤ ∫ _t in a..b, C :=
            intervalIntegral.integral_mono_on (μ := volume) hab
              ((slZ_continuous (hr_int k) lam).abs.intervalIntegrable a b)
              (continuous_const.intervalIntegrable a b)
              (fun t ht => (hYZ_bd k t ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩).2)
        _ = C * (b - a) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hZ_diff : ∀ a b : ℝ, a ∈ I01 → b ∈ I01 → a ≤ b →
        |zk k b - zk k a| ≤ C * (B * (b - a) ^ α + |lam| * (b - a)) := by
      intro a b ha hb hab
      have hint_f : IntegrableOn (fun t => (r k t - lam) * yk k t) I01 volume :=
        integrableOn_mul_continuousOn ((hr_int k).sub (integrableOn_const_I01 lam))
          (slY_continuous (hr_int k) lam).continuousOn
      have heq : zk k b - zk k a = ∫ t in a..b, (r k t - lam) * yk k t := by
        dsimp only [yk, zk]
        rw [(slYZ_eq (hr_int k) lam b hb).2, (slYZ_eq (hr_int k) lam a ha).2]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (integrableOn_intervalIntegrable hint_f ⟨le_rfl, zero_le_one⟩ ha)
          (integrableOn_intervalIntegrable hint_f ha hb)
        linarith
      rw [heq]
      have hni : |∫ t in a..b, (r k t - lam) * yk k t| ≤ ∫ t in a..b, |(r k t - lam) * yk k t| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := fun t => (r k t - lam) * yk k t) hab
      have hmono : ∫ t in a..b, |(r k t - lam) * yk k t| ≤
          ∫ t in a..b, C * (|r k t| + |lam|) := by
        refine intervalIntegral.integral_mono_on hab
          (integrableOn_intervalIntegrable hint_f.abs ha hb)
          ((integrableOn_intervalIntegrable (hr_int k).abs ha hb).add
            continuousOn_const.intervalIntegrable |>.const_mul C) fun t ht => ?_
        rw [abs_mul]
        have ht_unit : t ∈ I01 := ⟨le_trans ha.1 ht.1, le_trans ht.2 hb.2⟩
        have h1 : |r k t - lam| ≤ |r k t| + |lam| := abs_sub _ _
        have h2 : |yk k t| ≤ C := (hYZ_bd k t ht_unit).1
        calc |r k t - lam| * |yk k t|
            ≤ (|r k t| + |lam|) * C := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = C * (|r k t| + |lam|) := mul_comm _ _
      have hr_ab := (intervalIntegral_abs_le_eLpNorm hp (hr_mem k) ha hb hab).trans
        (mul_le_mul_of_nonneg_right (hr_bd k) (Real.rpow_nonneg (sub_nonneg.mpr hab) _))
      have heval : ∫ t in a..b, C * (|r k t| + |lam|) =
          C * ((∫ t in a..b, |r k t|) + |lam| * (b - a)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (integrableOn_intervalIntegrable (hr_int k).abs ha hb)
            continuousOn_const.intervalIntegrable,
          intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)]
      calc |∫ t in a..b, (r k t - lam) * yk k t|
          ≤ C * ((∫ t in a..b, |r k t|) + |lam| * (b - a)) := (hni.trans hmono).trans_eq heval
        _ ≤ C * (B * (b - a) ^ α + |lam| * (b - a)) := by
            gcongr
    have hy_lt : |yk k x₀.1 - yk k x.1| < ε := by
      have h1 : |yk k x₀.1 - yk k x.1| ≤ C * |x.1 - x₀.1| := by
        rcases le_total x₀.1 x.1 with hle | hle
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact hY_diff x₀.1 x.1 x₀.2 x.2 hle
        · rw [abs_sub_comm x.1, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact hY_diff x.1 x₀.1 x.2 x₀.2 hle
      have h2 : C * |x.1 - x₀.1| < K₁ * (ε / K₁) := by
        calc C * |x.1 - x₀.1| ≤ C * |x.1 - x₀.1| ^ α := mul_le_mul_of_nonneg_left hlin_le_pow hC_pos.le
          _ ≤ K₁ * |x.1 - x₀.1| ^ α := mul_le_mul_of_nonneg_right
                (by dsimp only [K₁]; nlinarith [abs_nonneg lam]) (Real.rpow_nonneg (abs_nonneg _) _)
          _ < K₁ * (ε / K₁) := mul_lt_mul_of_pos_left hpow_lt hK₁_pos
      rw [mul_div_cancel₀ ε hK₁_pos.ne'] at h2; linarith
    have hz_lt : |zk k x₀.1 - zk k x.1| < ε := by
      have h1 : |zk k x₀.1 - zk k x.1| ≤ C * (B * |x.1 - x₀.1| ^ α + |lam| * |x.1 - x₀.1|) := by
        rcases le_total x₀.1 x.1 with hle | hle
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact hZ_diff x₀.1 x.1 x₀.2 x.2 hle
        · rw [abs_sub_comm x.1, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact hZ_diff x.1 x₀.1 x.2 x₀.2 hle
      have h2 : C * (B * |x.1 - x₀.1| ^ α + |lam| * |x.1 - x₀.1|) < K₁ * (ε / K₁) := by
        calc C * (B * |x.1 - x₀.1| ^ α + |lam| * |x.1 - x₀.1|)
            ≤ C * (B * |x.1 - x₀.1| ^ α + |lam| * |x.1 - x₀.1| ^ α) := by
              gcongr
          _ = C * (B + |lam|) * |x.1 - x₀.1| ^ α := by ring
          _ ≤ K₁ * |x.1 - x₀.1| ^ α := mul_le_mul_of_nonneg_right
                (by dsimp only [K₁]; nlinarith) (Real.rpow_nonneg (abs_nonneg _) _)
          _ < K₁ * (ε / K₁) := mul_lt_mul_of_pos_left hpow_lt hK₁_pos
      rw [mul_div_cancel₀ ε hK₁_pos.ne'] at h2; linarith
    change dist (yk k x₀.1, zk k x₀.1) (yk k x.1, zk k x.1) < ε
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hy_lt, hz_lt⟩
  have hcomp : IsCompact (closure (Set.range G)) :=
    BoundedContinuousFunction.arzela_ascoli
      (Set.Icc (-C) C ×ˢ Set.Icc (-C) C)
      (isCompact_Icc.prod isCompact_Icc)
      (Set.range G)
      (by rintro _ x ⟨k, rfl⟩; exact hG_range k x)
      hG_equi
  obtain ⟨Glim, _, ψ, hψ_mono, hψ_tend⟩ :=
    hcomp.tendsto_subseq (fun k => subset_closure ⟨k, rfl⟩)
  let y : ℝ → ℝ := fun x => (Glim (Set.projIcc 0 1 zero_le_one x)).1
  let z : ℝ → ℝ := fun x => (Glim (Set.projIcc 0 1 zero_le_one x)).2
  have hy_cont : Continuous y := continuous_fst.comp (Glim.continuous.comp continuous_projIcc)
  have hz_cont : Continuous z := continuous_snd.comp (Glim.continuous.comp continuous_projIcc)
  have hunif_yz : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ I01,
      |yk (ψ k) x - y x| ≤ ε ∧ |zk (ψ k) x - z x| ≤ ε := by
    intro ε hε
    rw [Metric.tendsto_atTop] at hψ_tend
    obtain ⟨K, hK⟩ := hψ_tend ε hε
    refine ⟨K, fun k hk x hx => ?_⟩
    have hd : dist (G (ψ k) ⟨x, hx⟩) (Glim ⟨x, hx⟩) ≤ ε :=
      (BoundedContinuousFunction.dist_coe_le_dist _).trans (hK k hk).le
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd
    have hproj : Set.projIcc 0 1 zero_le_one x = ⟨x, hx⟩ := Set.projIcc_of_mem zero_le_one hx
    exact ⟨by simpa [G, y, hproj] using hd.1, by simpa [G, z, hproj] using hd.2⟩
  have hunif_Q : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ I01, |Qk (ψ k) x - Q x| ≤ ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := hprim ε hε
    exact ⟨K, fun k hk x hx => hK (ψ k) (le_trans hk (hψ_mono.id_le k)) x hx⟩
  -- Helper: uniform convergence on `I01` implies convergence of `∫_0^x`
  have hint_unif : ∀ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
      (∀ k, ContinuousOn (f k) I01) → ContinuousOn g I01 →
      (∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ I01, |f k t - g t| ≤ ε) →
      ∀ x ∈ I01, Tendsto (fun k => ∫ t in (0 : ℝ)..x, f k t) atTop (𝓝 (∫ t in (0 : ℝ)..x, g t)) := by
    intro f g hf hg hun x hx
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := hun (ε / 2) (half_pos hε)
    refine ⟨K, fun k hk => ?_⟩
    have hsub0x : Set.uIcc (0 : ℝ) x ⊆ I01 := by
      rw [Set.uIcc_of_le hx.1]; exact fun t ht => ⟨ht.1, le_trans ht.2 hx.2⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      ((hf k).mono hsub0x).intervalIntegrable (hg.mono hsub0x).intervalIntegrable]
    have hni : |∫ t in (0 : ℝ)..x, (f k t - g t)| ≤ ∫ t in (0 : ℝ)..x, |f k t - g t| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun t => f k t - g t) hx.1
    have hmono : ∫ t in (0 : ℝ)..x, |f k t - g t| ≤ ∫ _t in (0 : ℝ)..x, (ε / 2) :=
      intervalIntegral.integral_mono_on hx.1
        ((((hf k).sub hg).abs).mono hsub0x).intervalIntegrable
        continuousOn_const.intervalIntegrable
        (fun t ht => hK k hk t ⟨ht.1, le_trans ht.2 hx.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hxle : x * (ε / 2) ≤ ε / 2 := by nlinarith [hx.2]
    linarith
  -- Step 3: Prove `(y, z)` solves the Volterra IVP for `(q, lam)` using `ibp_volterra`!
  have hQ_cont : ContinuousOn Q I01 := by
    have hi : IntegrableOn q (Set.uIcc 0 1) volume := by
      simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using hq_int
    simpa [I01, Set.uIcc_of_le (zero_le_one' ℝ)] using
      intervalIntegral.continuousOn_primitive_interval (μ := volume) hi
  have hQk_cont : ∀ k, ContinuousOn (Qk k) I01 := fun k => by
    have hi : IntegrableOn (r k) (Set.uIcc 0 1) volume := by
      simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using hr_int k
    simpa [I01, Set.uIcc_of_le (zero_le_one' ℝ)] using
      intervalIntegral.continuousOn_primitive_interval (μ := volume) hi
  obtain ⟨BQ, hBQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ_cont
  have hBQ_nn : 0 ≤ BQ := le_trans (norm_nonneg _) (hBQ 0 ⟨le_rfl, zero_le_one⟩)
  have hunif_Qz : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ I01,
      |Qk (ψ k) t * zk (ψ k) t - Q t * z t| ≤ ε := by
    intro ε hε
    set D : ℝ := C + BQ + 1
    have hD_pos : 0 < D := by positivity
    obtain ⟨K₁, hK₁⟩ := hunif_Q (ε / (2 * D)) (div_pos hε (by positivity))
    obtain ⟨K₂, hK₂⟩ := hunif_yz (ε / (2 * D)) (div_pos hε (by positivity))
    refine ⟨max K₁ K₂, fun k hk t ht => ?_⟩
    have h1 := hK₁ k (le_trans (le_max_left _ _) hk) t ht
    have h2 := (hK₂ k (le_trans (le_max_right _ _) hk) t ht).2
    have hzk_le : |zk (ψ k) t| ≤ C := (hYZ_bd (ψ k) t ht).2
    have hQ_le : |Q t| ≤ BQ := by simpa [Real.norm_eq_abs] using hBQ t ht
    have hsplit : Qk (ψ k) t * zk (ψ k) t - Q t * z t =
        (Qk (ψ k) t - Q t) * zk (ψ k) t + Q t * (zk (ψ k) t - z t) := by ring
    rw [hsplit]
    calc |(Qk (ψ k) t - Q t) * zk (ψ k) t + Q t * (zk (ψ k) t - z t)|
        ≤ |(Qk (ψ k) t - Q t) * zk (ψ k) t| + |Q t * (zk (ψ k) t - z t)| := abs_add_le _ _
      _ = |Qk (ψ k) t - Q t| * |zk (ψ k) t| + |Q t| * |zk (ψ k) t - z t| := by rw [abs_mul, abs_mul]
      _ ≤ (ε / (2 * D)) * C + BQ * (ε / (2 * D)) := add_le_add
            (mul_le_mul h1 hzk_le (abs_nonneg _) (by positivity))
            (mul_le_mul hQ_le h2 (abs_nonneg _) hBQ_nn)
      _ = (C + BQ) * (ε / (2 * D)) := by ring
      _ ≤ D * (ε / (2 * D)) := mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) (by positivity)
      _ ≤ ε := by
          have : D * (ε / (2 * D)) = ε / 2 := by field_simp [hD_pos.ne']
          linarith
  have hsol_q : ∀ x ∈ I01, y x = (∫ t in (0 : ℝ)..x, z t) ∧
      z x = 1 + ∫ t in (0 : ℝ)..x, (q t - lam) * y t := by
    intro x hx
    have hy_pt : Tendsto (fun k => yk (ψ k) x) atTop (𝓝 (y x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := hunif_yz (ε / 2) (half_pos hε)
      exact ⟨K, fun k hk => lt_of_le_of_lt (by simpa [Real.dist_eq] using (hK k hk x hx).1) (half_lt_self hε)⟩
    have hz_pt : Tendsto (fun k => zk (ψ k) x) atTop (𝓝 (z x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := hunif_yz (ε / 2) (half_pos hε)
      exact ⟨K, fun k hk => lt_of_le_of_lt (by simpa [Real.dist_eq] using (hK k hk x hx).2) (half_lt_self hε)⟩
    have hQ_pt : Tendsto (fun k => Qk (ψ k) x) atTop (𝓝 (Q x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K, hK⟩ := hunif_Q (ε / 2) (half_pos hε)
      exact ⟨K, fun k hk => lt_of_le_of_lt (by simpa [Real.dist_eq] using hK k hk x hx) (half_lt_self hε)⟩
    have hy_eq : y x = ∫ t in (0 : ℝ)..x, z t := by
      have hlim2 : Tendsto (fun k => yk (ψ k) x) atTop (𝓝 (∫ t in (0 : ℝ)..x, z t)) := by
        have heq : (fun k => yk (ψ k) x) = (fun k => ∫ t in (0 : ℝ)..x, zk (ψ k) t) := by
          ext k; exact (slYZ_eq (hr_int (ψ k)) lam x hx).1
        rw [heq]
        exact hint_unif (fun k => zk (ψ k)) z
          (fun k => (slZ_continuous (hr_int (ψ k)) lam).continuousOn) hz_cont.continuousOn
          (fun ε hε => by obtain ⟨K, hK⟩ := hunif_yz ε hε; exact ⟨K, fun k hk t ht => (hK k hk t ht).2⟩)
          x hx
      exact tendsto_nhds_unique hy_pt hlim2
    refine ⟨hy_eq, ?_⟩
    -- Rewrite `zk (ψ k) x` via `ibp_volterra` and pass to limit!
    have hzk_ibp : ∀ k, zk (ψ k) x = 1 + (Qk (ψ k) x * yk (ψ k) x -
        ∫ t in (0 : ℝ)..x, Qk (ψ k) t * zk (ψ k) t) - lam * ∫ t in (0 : ℝ)..x, yk (ψ k) t := by
      intro k
      have h2 := (slYZ_eq (hr_int (ψ k)) lam x hx).2
      have hsplit : ∫ t in (0 : ℝ)..x, (r (ψ k) t - lam) * yk (ψ k) t =
          (∫ t in (0 : ℝ)..x, r (ψ k) t * yk (ψ k) t) -
          lam * ∫ t in (0 : ℝ)..x, yk (ψ k) t := by
        have hrew : (fun t => (r (ψ k) t - lam) * yk (ψ k) t) =
            (fun t => r (ψ k) t * yk (ψ k) t - lam * yk (ψ k) t) := by ext t; ring
        rw [hrew, intervalIntegral.integral_sub
          (integrableOn_intervalIntegrable
            (integrableOn_mul_continuousOn (hr_int (ψ k)) (slY_continuous (hr_int (ψ k)) lam).continuousOn)
            ⟨le_rfl, zero_le_one⟩ hx)
          (((slY_continuous (hr_int (ψ k)) lam).const_mul lam).intervalIntegrable 0 x),
          intervalIntegral.integral_const_mul]
      have hibp := ibp_volterra (hr_int (ψ k)) (slZ_continuous (hr_int (ψ k)) lam).continuousOn hx
      have hcongr : ∫ s in (0 : ℝ)..x, r (ψ k) s * yk (ψ k) s =
          ∫ s in (0 : ℝ)..x, r (ψ k) s * (∫ t in (0 : ℝ)..s, zk (ψ k) t) :=
        intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le hx.1] at hs
          dsimp only [yk, zk]
          rw [(slYZ_eq (hr_int (ψ k)) lam s ⟨hs.1, le_trans hs.2 hx.2⟩).1]
      have hy_x : ∫ t in (0 : ℝ)..x, zk (ψ k) t = yk (ψ k) x :=
        ((slYZ_eq (hr_int (ψ k)) lam x hx).1).symm
      rw [hcongr, hibp, hy_x] at hsplit
      dsimp only [Qk]
      linarith
    have hQz_lim := hint_unif (fun k t => Qk (ψ k) t * zk (ψ k) t) (fun t => Q t * z t)
      (fun k => (hQk_cont (ψ k)).mul (slZ_continuous (hr_int (ψ k)) lam).continuousOn)
      (hQ_cont.mul hz_cont.continuousOn) hunif_Qz x hx
    have hy_int_lim := hint_unif (fun k => yk (ψ k)) y
      (fun k => (slY_continuous (hr_int (ψ k)) lam).continuousOn) hy_cont.continuousOn
      (fun ε hε => by obtain ⟨K, hK⟩ := hunif_yz ε hε; exact ⟨K, fun k hk t ht => (hK k hk t ht).1⟩)
      x hx
    have hlim_rhs : Tendsto (fun k => zk (ψ k) x) atTop
        (𝓝 (1 + (Q x * y x - ∫ t in (0 : ℝ)..x, Q t * z t) - lam * ∫ t in (0 : ℝ)..x, y t)) := by
      have heq : (fun k => zk (ψ k) x) = (fun k => 1 + (Qk (ψ k) x * yk (ψ k) x -
          ∫ t in (0 : ℝ)..x, Qk (ψ k) t * zk (ψ k) t) - lam * ∫ t in (0 : ℝ)..x, yk (ψ k) t) :=
        funext hzk_ibp
      rw [heq]
      exact (tendsto_const_nhds.add ((hQ_pt.mul hy_pt).sub hQz_lim)).sub (hy_int_lim.const_mul lam)
    have hz_ibp_eq : z x = 1 + (Q x * y x - ∫ t in (0 : ℝ)..x, Q t * z t) -
        lam * ∫ t in (0 : ℝ)..x, y t := tendsto_nhds_unique hz_pt hlim_rhs
    -- Apply `ibp_volterra` in reverse for `q`!
    have hibp_q := ibp_volterra hq_int hz_cont.continuousOn hx
    have hcongr_q : ∫ s in (0 : ℝ)..x, q s * y s =
        ∫ s in (0 : ℝ)..x, q s * (∫ t in (0 : ℝ)..s, z t) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hx.1] at hs
      have hsI : s ∈ I01 := ⟨hs.1, le_trans hs.2 hx.2⟩
      have hys : y s = ∫ t in (0 : ℝ)..s, z t := by
        have hy_pts : Tendsto (fun k => yk (ψ k) s) atTop (𝓝 (y s)) := by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨K, hK⟩ := hunif_yz (ε / 2) (half_pos hε)
          exact ⟨K, fun k hk => lt_of_le_of_lt (by simpa [Real.dist_eq] using (hK k hk s hsI).1) (half_lt_self hε)⟩
        have hlim2s : Tendsto (fun k => yk (ψ k) s) atTop (𝓝 (∫ t in (0 : ℝ)..s, z t)) := by
          have heq : (fun k => yk (ψ k) s) = (fun k => ∫ t in (0 : ℝ)..s, zk (ψ k) t) := by
            ext k; exact (slYZ_eq (hr_int (ψ k)) lam s hsI).1
          rw [heq]
          exact hint_unif (fun k => zk (ψ k)) z
            (fun k => (slZ_continuous (hr_int (ψ k)) lam).continuousOn) hz_cont.continuousOn
            (fun ε hε => by obtain ⟨K, hK⟩ := hunif_yz ε hε; exact ⟨K, fun k hk t ht => (hK k hk t ht).2⟩)
            s hsI
        exact tendsto_nhds_unique hy_pts hlim2s
      rw [hys]
    have hsplit_q : ∫ t in (0 : ℝ)..x, (q t - lam) * y t =
        (∫ t in (0 : ℝ)..x, q t * y t) - lam * ∫ t in (0 : ℝ)..x, y t := by
      have hrew : (fun t => (q t - lam) * y t) = (fun t => q t * y t - lam * y t) := by ext t; ring
      rw [hrew, intervalIntegral.integral_sub
        (integrableOn_intervalIntegrable (integrableOn_mul_continuousOn hq_int hy_cont.continuousOn)
          ⟨le_rfl, zero_le_one⟩ hx)
        ((hy_cont.const_mul lam).intervalIntegrable 0 x),
        intervalIntegral.integral_const_mul]
    rw [hcongr_q, hibp_q, ← hy_eq] at hsplit_q
    dsimp only [Q] at hz_ibp_eq
    linarith
  have huniq := slYZ_unique hq_int lam hy_cont.continuousOn hz_cont.continuousOn hsol_q
  -- Step 4: Winding-angle preservation ⇒ `pruferTheta q hq_int lam 1 = m * π`
  rw [isNthDirichletEigenvalue_iff_pruferTheta hq_int hm lam]
  have hρ_cont : ContinuousOn (pruferRho q hq_int lam) I01 := by
    have hfu : IntegrableOn (fun t => (1 + q t - lam) * Real.sin (pruferTheta q hq_int lam t) *
        Real.cos (pruferTheta q hq_int lam t)) (Set.uIcc 0 1) volume := by
      rw [Set.uIcc_of_le zero_le_one]
      have hsc : ContinuousOn (fun t => Real.sin (pruferTheta q hq_int lam t) *
          Real.cos (pruferTheta q hq_int lam t)) I01 :=
        ((Real.continuous_sin.comp (pruferTheta_continuous hq_int lam)).mul
          (Real.continuous_cos.comp (pruferTheta_continuous hq_int lam))).continuousOn
      simpa [mul_assoc] using integrableOn_mul_continuousOn
        (((integrableOn_const_I01 1).add hq_int).sub (integrableOn_const_I01 lam)) hsc
    have hu_cont : ContinuousOn (pruferU q hq_int lam) I01 := by
      change ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, (1 + q t - lam) *
        Real.sin (pruferTheta q hq_int lam t) * Real.cos (pruferTheta q hq_int lam t)) I01
      simpa [I01, Set.uIcc_of_le (zero_le_one' ℝ)] using
        intervalIntegral.continuousOn_primitive_interval (μ := volume) hfu
    exact Real.continuous_exp.comp_continuousOn hu_cont
  obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hρ_cont
  set ρ_min : ℝ := pruferRho q hq_int lam x_min
  have hρ_min_pos : 0 < ρ_min := pruferRho_pos hq_int lam x_min
  obtain ⟨K, hK⟩ := hunif_yz (ρ_min / 4) (by positivity)
  have hK_bd := hK K le_rfl
  let Δ : ℝ → ℝ := fun x => pruferTheta (r (ψ K)) (hr_int (ψ K)) lam x - pruferTheta q hq_int lam x
  have hΔ_cont : ContinuousOn Δ I01 :=
    ((pruferTheta_continuous (hr_int (ψ K)) lam).sub (pruferTheta_continuous hq_int lam)).continuousOn
  have hΔ0 : Δ 0 = 0 := by simp [Δ, pruferTheta_zero]
  have hcos_pos : ∀ x ∈ I01, 0 < Real.cos (Δ x) := by
    intro x hx
    set ρ₁ := pruferRho (r (ψ K)) (hr_int (ψ K)) lam x
    set ρ₂ := pruferRho q hq_int lam x
    have hρ₁_pos : 0 < ρ₁ := pruferRho_pos _ _ _
    have hρ₂_pos : 0 < ρ₂ := pruferRho_pos _ _ _
    have hρ₂_ge : ρ_min ≤ ρ₂ := hx_min hx
    have hdot : yk (ψ K) x * y x + zk (ψ K) x * z x = ρ₁ * ρ₂ * Real.cos (Δ x) := by
      have h1y := (slYZ_eq_prufer (hr_int (ψ K)) lam x hx).1
      have h1z := (slYZ_eq_prufer (hr_int (ψ K)) lam x hx).2
      have h2y := (huniq x hx).1.trans (slYZ_eq_prufer hq_int lam x hx).1
      have h2z := (huniq x hx).2.trans (slYZ_eq_prufer hq_int lam x hx).2
      dsimp only [yk, zk, Δ, ρ₁, ρ₂]
      rw [h1y, h1z, h2y, h2z, Real.cos_sub]
      ring
    have hsq : y x ^ 2 + z x ^ 2 = ρ₂ ^ 2 := by
      have h2y := (huniq x hx).1.trans (slYZ_eq_prufer hq_int lam x hx).1
      have h2z := (huniq x hx).2.trans (slYZ_eq_prufer hq_int lam x hx).2
      rw [h2y, h2z]
      linear_combination ρ₂ ^ 2 * Real.sin_sq_add_cos_sq (pruferTheta q hq_int lam x)
    have hy_le_ρ : |y x| ≤ ρ₂ := by
      have h2y := (huniq x hx).1.trans (slYZ_eq_prufer hq_int lam x hx).1
      rw [h2y, abs_mul, abs_of_pos hρ₂_pos]
      exact mul_le_of_le_one_right hρ₂_pos.le (Real.abs_sin_le_one _)
    have hz_le_ρ : |z x| ≤ ρ₂ := by
      have h2z := (huniq x hx).2.trans (slYZ_eq_prufer hq_int lam x hx).2
      rw [h2z, abs_mul, abs_of_pos hρ₂_pos]
      exact mul_le_of_le_one_right hρ₂_pos.le (Real.abs_cos_le_one _)
    have hdiff_x := hK_bd x hx
    have herr1 : -(ρ_min / 4 * ρ₂) ≤ (yk (ψ K) x - y x) * y x := by
      have h1 : |(yk (ψ K) x - y x) * y x| ≤ (ρ_min / 4) * ρ₂ := by
        rw [abs_mul]; exact mul_le_mul hdiff_x.1 hy_le_ρ (abs_nonneg _) (by positivity)
      exact (abs_le.mp h1).1
    have herr2 : -(ρ_min / 4 * ρ₂) ≤ (zk (ψ K) x - z x) * z x := by
      have h1 : |(zk (ψ K) x - z x) * z x| ≤ (ρ_min / 4) * ρ₂ := by
        rw [abs_mul]; exact mul_le_mul hdiff_x.2 hz_le_ρ (abs_nonneg _) (by positivity)
      exact (abs_le.mp h1).1
    have hdot_pos : 0 < yk (ψ K) x * y x + zk (ψ K) x * z x := by
      have hsplit : yk (ψ K) x * y x + zk (ψ K) x * z x =
          (y x ^ 2 + z x ^ 2) + (yk (ψ K) x - y x) * y x + (zk (ψ K) x - z x) * z x := by ring
      rw [hsplit, hsq]
      nlinarith
    rw [hdot] at hdot_pos
    exact pos_of_mul_pos_right hdot_pos (mul_pos hρ₁_pos hρ₂_pos).le
  have habs := abs_lt_pi_div_two_of_cos_pos hΔ_cont hΔ0 hcos_pos 1 ⟨zero_le_one, le_rfl⟩
  -- Also `y 1 = lim yk (ψ k) 1 = 0`, so `q` has eigenvalue `lam`, hence `θ_q 1 = k' * π`
  have hy1_zero : slY q hq_int lam 1 = 0 := by
    rw [← (huniq 1 ⟨zero_le_one, le_rfl⟩).1]
    have hy1_tend : Tendsto (fun k => yk (ψ k) 1) atTop (𝓝 (y 1)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K', hK'⟩ := hunif_yz (ε / 2) (half_pos hε)
      exact ⟨K', fun k hk => lt_of_le_of_lt (by simpa [Real.dist_eq] using (hK' k hk 1 ⟨zero_le_one, le_rfl⟩).1) (half_lt_self hε)⟩
    have hyk1_zero : ∀ k, yk (ψ k) 1 = 0 := fun k =>
      (isDirichletEigenvalue_iff_slY_one_eq_zero (hr_int (ψ k)) lam).mp (heig (ψ k)).1
    exact tendsto_nhds_unique hy1_tend ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k => (hyk1_zero k).symm)
  have hq_eig : IsDirichletEigenvalue q lam :=
    (isDirichletEigenvalue_iff_slY_one_eq_zero hq_int lam).mpr hy1_zero
  obtain ⟨k', _, hk'⟩ := (isDirichletEigenvalue_iff_exists_nat_mul_pi hq_int lam).mp hq_eig
  have hθK : pruferTheta (r (ψ K)) (hr_int (ψ K)) lam 1 = (m : ℝ) * Real.pi :=
    (isNthDirichletEigenvalue_iff_pruferTheta (hr_int (ψ K)) hm lam).mp (heig (ψ K))
  dsimp only [Δ] at habs
  rw [hθK, hk'] at habs
  have hmk_r : |(m : ℝ) - (k' : ℝ)| < 1 / 2 := by
    have h1 : |(m : ℝ) * Real.pi - (k' : ℝ) * Real.pi| = |(m : ℝ) - (k' : ℝ)| * Real.pi := by
      rw [← sub_mul, abs_mul, abs_of_pos Real.pi_pos]
    rw [h1] at habs
    nlinarith [Real.pi_pos]
  have hmk : k' = m := by
    have hlt := abs_lt.mp hmk_r
    have h1 : (m : ℤ) < (k' : ℤ) + 1 := by
      have : ((m : ℤ) : ℝ) < ((k' : ℤ) + 1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2 : (k' : ℤ) < (m : ℤ) + 1 := by
      have : ((k' : ℤ) : ℝ) < ((m : ℤ) + 1 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  rw [hk', hmk]

/-- Main theorem (He–Xia–Zhang Theorem 2.1): existence of a nearest `L^p` potential
with prescribed `m`-th Dirichlet eigenvalue for `1 < p ≤ ∞`. -/
theorem main_proof :
    ∀ (p : ℝ≥0∞) (m : ℕ) (q₀ : ℝ → ℝ) (eigenvalue : ℝ),
      1 < p → 0 < m → MemLp q₀ p unitMeasure →
      ∃ q : ℝ → ℝ, MemLp q p unitMeasure ∧ IsNthDirichletEigenvalue q m eigenvalue ∧
        ∀ r : ℝ → ℝ, MemLp r p unitMeasure → IsNthDirichletEigenvalue r m eigenvalue →
          eLpNorm (q - q₀) p unitMeasure ≤ eLpNorm (r - q₀) p unitMeasure := by
  intro p m q₀ eigenvalue hp hm hq₀
  let S : Set (ℝ → ℝ) := {r | MemLp r p unitMeasure ∧ IsNthDirichletEigenvalue r m eigenvalue}
  obtain ⟨r₀, hr₀_mem, hr₀_eig⟩ := exists_const_nthDirichletEigenvalue p hm eigenvalue
  have hS_ne : S.Nonempty := ⟨r₀, hr₀_mem, hr₀_eig⟩
  let vals : Set ℝ := (fun r => (eLpNorm (r - q₀) p unitMeasure).toReal) '' S
  have hvals_ne : vals.Nonempty := hS_ne.image _
  have hvals_bdd : BddBelow vals := ⟨0, by rintro _ ⟨r, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
  set I : ℝ := sInf vals
  have hI_nn : 0 ≤ I := le_csInf hvals_ne (by rintro _ ⟨r, _, rfl⟩; exact ENNReal.toReal_nonneg)
  -- Pick a minimizing sequence `r n ∈ S` with `(eLpNorm (r n - q₀) p unitMeasure).toReal ≤ I + 1/(n+1)`
  have hmin_ex : ∀ n : ℕ, ∃ r ∈ S,
      (eLpNorm (r - q₀) p unitMeasure).toReal ≤ I + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : I < I + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨v, ⟨r, hrS, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hvals_ne hlt
    exact ⟨r, hrS, hv_lt.le⟩
  choose r hr_S hr_bd using hmin_ex
  -- Apply `lp_primitive_compactness` to `u n := r n - q₀`
  obtain ⟨φ, uLim, hφ_mono, huLim_mem, huLim_bd, huLim_unif⟩ :=
    lp_primitive_compactness hp hI_nn (fun n => r n - q₀)
      (fun n => (hr_S n).1.sub hq₀) hr_bd
  let q : ℝ → ℝ := q₀ + uLim
  have hq_mem : MemLp q p unitMeasure := hq₀.add huLim_mem
  have hq_sub : q - q₀ = uLim := by ext t; simp [q]
  -- Uniform `L^p` bound on `r (φ k)`
  set B : ℝ := (eLpNorm q₀ p unitMeasure).toReal + I + 1
  have hB_nn : 0 ≤ B := by linarith [ENNReal.toReal_nonneg (a := eLpNorm q₀ p unitMeasure)]
  have hrφ_bd : ∀ k, (eLpNorm (r (φ k)) p unitMeasure).toReal ≤ B := by
    intro k
    have htri : eLpNorm (r (φ k)) p unitMeasure ≤
        eLpNorm q₀ p unitMeasure + eLpNorm (r (φ k) - q₀) p unitMeasure := by
      have heq : r (φ k) = q₀ + (r (φ k) - q₀) := by ext t; simp
      conv_lhs => rw [heq]
      exact eLpNorm_add_le hq₀.aestronglyMeasurable ((hr_S (φ k)).1.sub hq₀).aestronglyMeasurable hp.le
    have hne : eLpNorm q₀ p unitMeasure + eLpNorm (r (φ k) - q₀) p unitMeasure ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hq₀.eLpNorm_ne_top, ((hr_S (φ k)).1.sub hq₀).eLpNorm_ne_top⟩
    have htr := ENNReal.toReal_mono hne htri
    rw [ENNReal.toReal_add hq₀.eLpNorm_ne_top ((hr_S (φ k)).1.sub hq₀).eLpNorm_ne_top] at htr
    have h1 : 1 / ((φ k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (φ k)]
    linarith [hr_bd (φ k)]
  -- Uniform convergence of primitives `∫_0^x r (φ k) → ∫_0^x q` on `I01`
  have hprim_r : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x ∈ I01,
      |(∫ t in (0 : ℝ)..x, r (φ k) t) - ∫ t in (0 : ℝ)..x, q t| ≤ ε := by
    intro ε hε
    obtain ⟨K, hK⟩ := huLim_unif ε hε
    refine ⟨K, fun k hk x hx => ?_⟩
    have hq₀_i := integrableOn_intervalIntegrable (memLp_integrableOn hp.le hq₀) ⟨le_rfl, zero_le_one⟩ hx
    have hu_i := integrableOn_intervalIntegrable (memLp_integrableOn hp.le ((hr_S (φ k)).1.sub hq₀))
      ⟨le_rfl, zero_le_one⟩ hx
    have huL_i := integrableOn_intervalIntegrable (memLp_integrableOn hp.le huLim_mem)
      ⟨le_rfl, zero_le_one⟩ hx
    have h1 : ∫ t in (0 : ℝ)..x, r (φ k) t =
        (∫ t in (0 : ℝ)..x, q₀ t) + ∫ t in (0 : ℝ)..x, (r (φ k) - q₀) t := by
      rw [← intervalIntegral.integral_add hq₀_i hu_i]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [Pi.sub_apply]
    have h2 : ∫ t in (0 : ℝ)..x, q t =
        (∫ t in (0 : ℝ)..x, q₀ t) + ∫ t in (0 : ℝ)..x, uLim t := by
      rw [← intervalIntegral.integral_add hq₀_i huL_i]
      rfl
    rw [h1, h2]
    have hcancel : ((∫ t in (0 : ℝ)..x, q₀ t) + ∫ t in (0 : ℝ)..x, (r (φ k) - q₀) t) -
        ((∫ t in (0 : ℝ)..x, q₀ t) + ∫ t in (0 : ℝ)..x, uLim t) =
        (∫ t in (0 : ℝ)..x, (r (φ k) - q₀) t) - ∫ t in (0 : ℝ)..x, uLim t := by ring
    rw [hcancel]
    exact hK k hk x hx
  have hq_eig : IsNthDirichletEigenvalue q m eigenvalue :=
    isNthDirichletEigenvalue_of_primitive_tendsto hp hm eigenvalue hB_nn
      (fun k => r (φ k)) q (fun k => (hr_S (φ k)).1) hrφ_bd hq_mem hprim_r
      (fun k => (hr_S (φ k)).2)
  refine ⟨q, hq_mem, hq_eig, fun r' hr'_mem hr'_eig => ?_⟩
  rw [hq_sub]
  have hr'_le : I ≤ (eLpNorm (r' - q₀) p unitMeasure).toReal :=
    csInf_le hvals_bdd ⟨r', ⟨hr'_mem, hr'_eig⟩, rfl⟩
  have htr_le : (eLpNorm uLim p unitMeasure).toReal ≤ (eLpNorm (r' - q₀) p unitMeasure).toReal :=
    huLim_bd.trans hr'_le
  exact (ENNReal.toReal_le_toReal huLim_mem.eLpNorm_ne_top (hr'_mem.sub hq₀).eLpNorm_ne_top).mp htr_le

end OMAProof_arxiv_2603_19824

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_19824.main :=
  OMAProof_arxiv_2603_19824.main_proof
