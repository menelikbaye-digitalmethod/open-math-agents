import OMAStatements.S_mo_410654
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace OMA.S_mo_410654

private lemma enorm_sq {E : Type*} [SeminormedAddGroup E] (x : E) :
    ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private noncomputable def density {d : ℕ} (v : Space d → ℝ) (x : Space d) : ℝ≥0∞ :=
  ‖v x‖ₑ ^ 2 + ‖fderiv ℝ v x‖ₑ ^ 2

private lemma measurable_density {d : ℕ} {v : Space d → ℝ} (hv : ContDiff ℝ 1 v) :
    Measurable (density v) :=
  (hv.continuous.measurable.enorm.pow_const _).add
    ((hv.continuous_fderiv one_ne_zero).measurable.enorm.pow_const _)

/-- The one-dimensional energy controls every value along a coordinate line. -/
private lemma slice_bound {d : ℕ} {v : Space d → ℝ} (hv : ContDiff ℝ 1 v)
    (hcv : HasCompactSupport v) (t : ℝ) (z : Fin d → ℝ) :
    ‖v (t, z)‖ₑ ^ 2 ≤ ∫⁻ s : ℝ, density v (s, z) := by
  let w : ℝ → ℝ := fun s ↦ v (s, z) ^ 2
  have hline : ContDiff ℝ 1 (fun s : ℝ ↦ (s, z)) :=
    contDiff_id.prodMk contDiff_const
  have hw : ContDiff ℝ 1 w := (hv.comp hline).pow 2
  have hemb : Topology.IsClosedEmbedding (fun s : ℝ ↦ (s, z)) := by
    refine ⟨isEmbedding_prodMkLeft z, ?_⟩
    have heq : range (fun s : ℝ ↦ (s, z)) = Prod.snd ⁻¹' {z} := by
      ext x
      simp [Prod.ext_iff, eq_comm]
    rw [heq]
    exact isClosed_singleton.preimage continuous_snd
  have hcw : HasCompactSupport w :=
    (hcv.comp_isClosedEmbedding hemb).comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num)
  have hderiv (s : ℝ) : HasDerivAt (fun r : ℝ ↦ v (r, z))
      (fderiv ℝ v (s, z) (1, 0)) s := by
    have hpair : HasDerivAt (fun r : ℝ ↦ (r, z)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
    exact ((hv.differentiable one_ne_zero (s, z)).hasFDerivAt).comp_hasDerivAt s hpair
  have hd (s : ℝ) : ‖deriv w s‖ₑ ≤ density v (s, z) := by
    have hnorm : ‖fderiv ℝ v (s, z) (1, 0)‖ ≤ ‖fderiv ℝ v (s, z)‖ := by
      simpa using (fderiv ℝ v (s, z)).le_opNorm (1, 0)
    have hreal : ‖deriv w s‖ ≤ ‖v (s, z)‖ ^ 2 + ‖fderiv ℝ v (s, z)‖ ^ 2 := by
      rw [show deriv w s = 2 * v (s, z) * fderiv ℝ v (s, z) (1, 0) by
        change deriv ((fun r : ℝ ↦ v (r, z)) ^ 2) s = _
        simpa using ((hderiv s).pow 2).deriv]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 2 * ‖v (s, z)‖ * ‖fderiv ℝ v (s, z)‖ :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ ≤ _ := two_mul_le_add_sq _ _
    simpa only [density, enorm_sq, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ofReal_norm]
      using ENNReal.ofReal_le_ofReal hreal
  have hw0 : ∀ᶠ a in atBot, w a = 0 := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hcw
    exact hcw.filter_mono atBot_le_cocompact
  obtain ⟨a, ha, hat⟩ := (hw0.and (eventually_le_atBot t)).exists
  have hwint : IntervalIntegrable (deriv w) volume a t :=
    (hw.continuous_deriv le_rfl).intervalIntegrable a t
  have hint : ∫ s in Ioc a t, deriv w s = w t := by
    rw [← intervalIntegral.integral_of_le hat,
      intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ hw.differentiable one_ne_zero s) hwint,
      ha, sub_zero]
  calc
    ‖v (t, z)‖ₑ ^ 2 = ‖w t‖ₑ := by
      rw [enorm_sq, ← ofReal_norm (w t), show w t = v (t, z) ^ 2 from rfl, norm_pow]
    _ ≤ ∫⁻ s in Ioc a t, ‖deriv w s‖ₑ := by
      rw [← hint]
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ s in Ioc a t, density v (s, z) := lintegral_mono hd
    _ ≤ ∫⁻ s : ℝ, density v (s, z) := lintegral_mono' Measure.restrict_le_self le_rfl

private lemma weighted_bound {d : ℕ} {v : Space d → ℝ}
    (hv : ContDiff ℝ 1 v) (hcv : HasCompactSupport v)
    {W : ℝ → ℝ≥0∞} (hW : Measurable W) :
    (∫⁻ x : Space d, W x.1 * ‖v x‖ₑ ^ 2) ≤ (∫⁻ t, W t) * energy v := by
  calc
    _ ≤ ∫⁻ x : Space d, W x.1 * (∫⁻ s : ℝ, density v (s, x.2)) :=
      lintegral_mono fun x ↦ mul_le_mul_right (slice_bound hv hcv x.1 x.2) _
    _ = _ := by
      change (∫⁻ x : Space d, W x.1 * (∫⁻ s : ℝ, density v (s, x.2))
          ∂(volume.prod volume)) = _
      rw [lintegral_prod_mul hW.aemeasurable (measurable_density hv).lintegral_prod_left'.aemeasurable]
      congr 1
      exact (lintegral_prod_symm' (density v) (measurable_density hv)).symm

private lemma energy_mul {d : ℕ} {v : Space d → ℝ} (hv : ContDiff ℝ 1 v)
    (hcv : HasCompactSupport v) {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m)
    {B : ℝ} (hB : ∀ t, ‖m t‖ ≤ B) {L : ℝ≥0∞}
    (hL : (∫⁻ t, ‖deriv m t‖ₑ ^ 2) ≤ L) :
    energy (fun x ↦ m x.1 * v x) ≤
      (ENNReal.ofReal (2 * B ^ 2) + 2 * L) * energy v := by
  let p : Space d → ℝ := fun x ↦ m x.1 * v x
  let W : ℝ → ℝ≥0∞ := fun t ↦ ‖deriv m t‖ₑ ^ 2
  let A := ENNReal.ofReal (2 * B ^ 2)
  have hW : Measurable W := (hm.continuous_deriv le_rfl).measurable.enorm.pow_const _
  have hfst : ‖ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      change ‖x.1‖ ≤ (1 : ℝ) * ‖x‖
      simpa only [one_mul] using norm_fst_le x
  have hpoint (x : Space d) : density p x ≤
      A * density v x + 2 * (W x.1 * ‖v x‖ₑ ^ 2) := by
    have hdm : HasFDerivAt (fun y : Space d ↦ m y.1)
        (deriv m x.1 • ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)) x := by
      change HasFDerivAt (m ∘ Prod.fst) _ x
      exact (hm.differentiable one_ne_zero x.1).hasDerivAt.comp_hasFDerivAt x
        (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)).hasFDerivAt
    have hp' := (hdm.mul (hv.differentiable one_ne_zero x).hasFDerivAt).fderiv
    have hderiv : ‖fderiv ℝ p x‖ ≤ ‖deriv m x.1‖ * ‖v x‖ + B * ‖fderiv ℝ v x‖ := by
      change ‖fderiv ℝ ((fun y : Space d ↦ m y.1) * v) x‖ ≤ _
      rw [hp']
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_smul, norm_smul, norm_smul]
          calc
            _ ≤ ‖m x.1‖ * ‖fderiv ℝ v x‖ + ‖v x‖ * ‖deriv m x.1‖ :=
              add_le_add_right (mul_le_mul_of_nonneg_left
                (mul_le_of_le_one_right (norm_nonneg _) hfst) (norm_nonneg _)) _
            _ ≤ B * ‖fderiv ℝ v x‖ + ‖v x‖ * ‖deriv m x.1‖ :=
              add_le_add_left (mul_le_mul_of_nonneg_right (hB x.1)
                (norm_nonneg (fderiv ℝ v x))) _
            _ = _ := by ring
    have hvalue : ‖p x‖ ≤ B * ‖v x‖ := by
      exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    have hsquare : ‖p x‖ ^ 2 + ‖fderiv ℝ p x‖ ^ 2 ≤
        (2 * B ^ 2) * (‖v x‖ ^ 2 + ‖fderiv ℝ v x‖ ^ 2) +
          2 * (‖deriv m x.1‖ ^ 2 * ‖v x‖ ^ 2) := by
      let a := ‖deriv m x.1‖ * ‖v x‖
      let c := B * ‖fderiv ℝ v x‖
      let q := (B * ‖v x‖) ^ 2
      calc
        _ ≤ q + (a + c) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) hvalue _)
            (pow_le_pow_left₀ (norm_nonneg _) hderiv _)
        _ ≤ q + 2 * (a ^ 2 + c ^ 2) := add_le_add_right add_sq_le _
        _ ≤ 2 * q + 2 * (a ^ 2 + c ^ 2) := by
          rw [two_mul q]
          exact add_le_add_left (le_add_of_nonneg_right (sq_nonneg _)) _
        _ = _ := by dsimp [a, c, q]; ring
    simp only [density, A, W, enorm_sq]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hsquare).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B ^ 2),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_mul (q := ‖deriv m x.1‖ ^ 2 * ‖v x‖ ^ 2)
        (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (sq_nonneg ‖deriv m x.1‖)]
    norm_num
  have hmeas : Measurable (fun x : Space d ↦ W x.1 * ‖v x‖ₑ ^ 2) :=
    (hW.comp measurable_fst).mul (hv.continuous.measurable.enorm.pow_const _)
  have hA : Measurable (fun x ↦ A * density v x) :=
    measurable_const.mul (measurable_density hv)
  calc
    energy p ≤ ∫⁻ x, A * density v x + 2 * (W x.1 * ‖v x‖ₑ ^ 2) :=
      lintegral_mono hpoint
    _ = A * energy v + 2 * (∫⁻ x : Space d, W x.1 * ‖v x‖ₑ ^ 2) := by
      rw [lintegral_add_left hA,
        lintegral_const_mul _ (measurable_density hv), lintegral_const_mul _ hmeas]
      rfl
    _ ≤ A * energy v + 2 * (L * energy v) :=
      add_le_add_right (mul_le_mul_right ((weighted_bound hv hcv hW).trans
        (mul_le_mul_left hL _)) _) _
    _ = _ := by rw [add_mul, mul_assoc]

/-- Uniform limits of bounded one-variable multipliers with uniformly square-integrable
derivatives act on the entire Sobolev space. -/
private lemma multiplier_of_approx {d : ℕ} {b : ℝ → ℝ} (hb : Continuous b)
    {B : ℝ} (hB : ∀ t, ‖b t‖ ≤ B) {L : ℝ≥0∞} (hL : L < ⊤)
    (hApprox : ∀ η : ℝ, 0 < η → ∃ m : ℝ → ℝ, ContDiff ℝ 1 m ∧
      (∀ t, ‖m t‖ ≤ B) ∧ (∫⁻ t, ‖deriv m t‖ₑ ^ 2) ≤ L ∧
      ∀ t, ‖m t - b t‖ ≤ η)
    {u : Space d → ℝ} (hu : Sobolev u) : Sobolev (fun x ↦ b x.1 * u x) := by
  obtain ⟨hu, C, hC, hU⟩ := hu
  have hbmeas : AEStronglyMeasurable (fun x : Space d ↦ b x.1) volume :=
    (hb.comp continuous_fst).aestronglyMeasurable
  have hBu : MemLp (fun x ↦ b x.1 * u x) 2 volume :=
    hu.of_le_mul (hbmeas.mul hu.1) <| ae_of_all _ fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB x.1) (norm_nonneg _)
  let A := ENNReal.ofReal (2 * B ^ 2) + 2 * L
  have hA : A < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (by norm_num) hL⟩
  refine ⟨hBu, A * C, ENNReal.mul_lt_top hA hC, ?_⟩
  intro ε hε
  let U := (eLpNorm u 2 volume).toReal
  have hU' : ENNReal.ofReal U = eLpNorm u 2 volume := ENNReal.ofReal_toReal hu.2.ne
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hU₀ : 0 ≤ U := ENNReal.toReal_nonneg
  let δ := ε / (2 * (B + 1))
  let η := ε / (2 * (U + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨v, hv, hcv, hEv, hdist⟩ := hU δ hδ
  obtain ⟨m, hm, hmB, hmL, hmb⟩ := hApprox η hη
  let p : Space d → ℝ := fun x ↦ m x.1 * v x
  have hmCont : ContDiff ℝ 1 (fun x : Space d ↦ m x.1) := hm.comp contDiff_fst
  have hp : ContDiff ℝ 1 p := hmCont.mul hv
  have hcp : HasCompactSupport p := HasCompactSupport.mul_left hcv
  refine ⟨p, hp, hcp, (energy_mul hv hcv hm hmB hmL).trans (mul_le_mul_right hEv A), ?_⟩
  let f : Space d → ℝ := fun x ↦ m x.1 * (v x - u x)
  let g : Space d → ℝ := fun x ↦ (m x.1 - b x.1) * u x
  have heq : (fun x ↦ p x - b x.1 * u x) = f + g := by
    funext x
    change m x.1 * v x - b x.1 * u x =
      m x.1 * (v x - u x) + (m x.1 - b x.1) * u x
    ring
  have hmmeas := hmCont.continuous.aestronglyMeasurable (μ := (volume : Measure (Space d)))
  have hf : AEStronglyMeasurable f volume :=
    hmmeas.mul (hv.continuous.aestronglyMeasurable.sub hu.1)
  have hg : AEStronglyMeasurable g volume := (hmmeas.sub hbmeas).mul hu.1
  have small (a : ℝ) (ha : 0 ≤ a) : a * (ε / (2 * (a + 1))) < ε / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    calc
      _ < (a + 1) * ε := mul_lt_mul_of_pos_right (lt_add_of_pos_right a zero_lt_one) hε
      _ = _ := by ring
  have hf' : eLpNorm f 2 volume < ENNReal.ofReal (ε / 2) := by
    calc
      _ ≤ ENNReal.ofReal B * eLpNorm (fun x ↦ v x - u x) 2 volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x ↦ by
          change ‖m x.1 * (v x - u x)‖ ≤ _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hmB x.1) (norm_nonneg _)) _
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal δ := mul_le_mul_right hdist.le _
      _ = ENNReal.ofReal (B * δ) := (ENNReal.ofReal_mul hB₀).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (small B hB₀)
  have hg' : eLpNorm g 2 volume < ENNReal.ofReal (ε / 2) := by
    calc
      _ ≤ ENNReal.ofReal η * eLpNorm u 2 volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x ↦ by
          change ‖(m x.1 - b x.1) * u x‖ ≤ _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hmb x.1) (norm_nonneg _)) _
      _ = ENNReal.ofReal (U * η) := by rw [← hU', mul_comm, ← ENNReal.ofReal_mul hU₀]
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (small U hU₀)
  rw [heq]
  calc
    _ ≤ eLpNorm f 2 volume + eLpNorm g 2 volume := eLpNorm_add_le hf hg (by norm_num)
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hf' hg'
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- The integrable singularity which will be the derivative of the multiplier. -/
private noncomputable def gradient (t : ℝ) : ℝ :=
  |t| ^ (-(1 / 4) : ℝ) * max (1 - |t|) 0

private lemma gradient_nonneg (t : ℝ) : 0 ≤ gradient t := by
  unfold gradient
  positivity

private lemma gradient_continuousAt {t : ℝ} (ht : t ≠ 0) : ContinuousAt gradient t := by
  have hpow := (Real.continuousAt_rpow_const |t| (-(1 / 4)) (Or.inl (abs_ne_zero.mpr ht))).comp
    continuous_abs.continuousAt
  exact hpow.mul ((continuous_const.sub continuous_abs).max continuous_const).continuousAt

private lemma gradient_measurable : Measurable gradient := by
  have h : ContinuousOn gradient ({0} : Set ℝ)ᶜ :=
    fun t ht ↦ (gradient_continuousAt (by simpa using ht)).continuousWithinAt
  exact h.measurable_of_countable_compl (by simp)

private lemma integrable_cut_power {a : ℝ} (ha : -1 < a) :
    Integrable ((Ioo (-1 : ℝ) 1).indicator fun t ↦ |t| ^ a) := by
  rw [integrable_indicator_iff measurableSet_Ioo]
  have hpos : IntervalIntegrable (fun t : ℝ ↦ |t| ^ a) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 ha).congr_fun ?_
      measurableSet_Ioo
    intro t ht
    change t ^ a = |t| ^ a
    rw [abs_of_pos ht.1]
  have hneg : IntervalIntegrable (fun t : ℝ ↦ |t| ^ a) volume (-1) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa using hpos.symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 (hneg.trans hpos)

private lemma integrable_gradient_pow (n : ℕ) (hn : n ≠ 0)
    (hn' : -1 < (-(1 / 4) : ℝ) * n) :
    Integrable (fun t ↦ gradient t ^ n) := by
  refine (integrable_cut_power hn').mono'
    (gradient_measurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (pow_nonneg (gradient_nonneg _) _)]
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · rw [indicator_of_mem ht, Real.rpow_mul_natCast (abs_nonneg _)]
    apply pow_le_pow_left₀ (gradient_nonneg _)
    unfold gradient
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _)
      (max_le (sub_le_self _ (abs_nonneg t)) zero_le_one)
  · rw [indicator_of_notMem ht]
    have ht' : 1 ≤ |t| := by
      by_contra! h
      exact ht (abs_lt.mp h)
    simp [gradient, max_eq_right (sub_nonpos.mpr ht'), zero_pow hn]

private lemma gradient_integrable : Integrable gradient := by
  simpa using integrable_gradient_pow 1 (by norm_num) (by norm_num)

private lemma gradient_energy_finite : (∫⁻ t, ‖gradient t‖ₑ ^ 2) < ⊤ := by
  have h := integrable_gradient_pow 2 (by norm_num) (by norm_num)
  simpa only [hasFiniteIntegral_iff_enorm, ← ofReal_norm, Real.norm_of_nonneg
    (sq_nonneg _), Real.norm_of_nonneg (gradient_nonneg _),
    ENNReal.ofReal_pow (gradient_nonneg _)] using h.hasFiniteIntegral

private noncomputable def regularizedGradient (n : ℕ) (t : ℝ) : ℝ :=
  (max (1 / ((n : ℝ) + 1)) |t|) ^ (-(1 / 4) : ℝ) * max (1 - |t|) 0

private lemma regularizedGradient_nonneg (n : ℕ) (t : ℝ) : 0 ≤ regularizedGradient n t := by
  unfold regularizedGradient
  positivity

private lemma regularizedGradient_continuous (n : ℕ) : Continuous (regularizedGradient n) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let floor : ℝ := 1 / ((n : ℝ) + 1)
  have hx : 0 < max floor |t| :=
    lt_of_lt_of_le (by dsimp [floor]; positivity) (le_max_left _ _)
  have hm : ContinuousAt (fun s : ℝ ↦ max floor |s|) t :=
    (continuous_const.max continuous_abs).continuousAt
  have hpow : ContinuousAt (fun s : ℝ ↦ (max floor |s|) ^ (-(1 / 4) : ℝ)) t :=
    ContinuousAt.comp' (f := fun s : ℝ ↦ max floor |s|) (x := t)
      (Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')) hm
  exact hpow.mul ((continuous_const.sub continuous_abs).max continuous_const).continuousAt

private lemma ae_ne_zero : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
  rw [ae_iff]
  simp

private lemma regularizedGradient_le (n : ℕ) : ∀ᵐ t ∂volume, regularizedGradient n t ≤ gradient t := by
  filter_upwards [ae_ne_zero] with t ht
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ht) (le_max_right _ _) (by norm_num))
    (le_max_right _ _)

private lemma regularizedGradient_integrable (n : ℕ) : Integrable (regularizedGradient n) := by
  refine gradient_integrable.mono' (regularizedGradient_continuous n).aestronglyMeasurable ?_
  filter_upwards [regularizedGradient_le n] with t ht
  rwa [Real.norm_of_nonneg (regularizedGradient_nonneg n t)]

private lemma integral_regularizedGradient_tendsto :
    Tendsto (fun n ↦ ∫ t, regularizedGradient n t) atTop (𝓝 (∫ t, gradient t)) := by
  refine tendsto_integral_filter_of_dominated_convergence gradient
    (Eventually.of_forall fun n ↦ (regularizedGradient_continuous n).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ?_) gradient_integrable ?_
  · filter_upwards [regularizedGradient_le n] with t ht
    rwa [Real.norm_of_nonneg (regularizedGradient_nonneg n t)]
  · filter_upwards [ae_ne_zero] with t ht
    have hδ : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_const_nhds.congr'
    filter_upwards [hδ.eventually_lt_const (abs_pos.mpr ht)] with n hn
    simp only [gradient, regularizedGradient, max_eq_right hn.le]

private noncomputable def primitive (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 + ∫ s in Iic t, f s

private lemma primitive_eq {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    primitive f t = primitive f 0 + ∫ s in 0..t, f s := by
  unfold primitive
  rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

private lemma primitive_continuous {f : ℝ → ℝ} (hf : Integrable f) :
    Continuous (primitive f) := by
  rw [show primitive f = fun t ↦ primitive f 0 + ∫ s in 0..t, f s from
    funext (primitive_eq hf)]
  exact (hf.continuous_primitive 0).const_add (primitive f 0)

private lemma primitive_hasDerivAt {f : ℝ → ℝ} (hf : Integrable f) (hm : Measurable f)
    {t : ℝ} (ht : ContinuousAt f t) : HasDerivAt (primitive f) (f t) t := by
  have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (a := 0) (b := t))
    hm.stronglyMeasurable.stronglyMeasurableAtFilter ht
  have heq : primitive f = fun x ↦ primitive f 0 + ∫ s in 0..x, f s :=
    funext (primitive_eq hf)
  rw [heq]
  exact h.const_add _

private lemma primitive_bounds {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (t : ℝ) : 1 ≤ primitive f t ∧ primitive f t ≤ 1 + ∫ s, f s := by
  have hn' : 0 ≤ᵐ[volume] f := ae_of_all _ hn
  exact ⟨le_add_of_nonneg_right (integral_nonneg hn),
    add_le_add_right (setIntegral_le_integral hf hn') _⟩

private lemma primitive_difference (n : ℕ) (t : ℝ) :
    ‖primitive (regularizedGradient n) t - primitive gradient t‖ ≤
      (∫ s, gradient s) - ∫ s, regularizedGradient n s := by
  have hni := regularizedGradient_integrable n
  have hnonneg : 0 ≤ᵐ[volume] (fun s ↦ gradient s - regularizedGradient n s) :=
    (regularizedGradient_le n).mono fun s hs ↦ sub_nonneg.mpr hs
  have hnn : 0 ≤ ∫ s in Iic t, gradient s - regularizedGradient n s :=
    integral_nonneg_of_ae (ae_restrict_of_ae hnonneg)
  calc
    _ = ∫ s in Iic t, gradient s - regularizedGradient n s := by
      rw [integral_sub gradient_integrable.integrableOn hni.integrableOn] at hnn ⊢
      unfold primitive
      rw [show 1 + (∫ s in Iic t, regularizedGradient n s) - (1 + ∫ s in Iic t, gradient s) =
        -((∫ s in Iic t, gradient s) - ∫ s in Iic t, regularizedGradient n s) by ring]
      rw [norm_neg, Real.norm_of_nonneg hnn]
    _ ≤ ∫ s, gradient s - regularizedGradient n s :=
      setIntegral_le_integral (gradient_integrable.sub hni) hnonneg
    _ = _ := integral_sub gradient_integrable hni

private lemma primitive_approx :
    ∀ η : ℝ, 0 < η → ∃ m : ℝ → ℝ, ContDiff ℝ 1 m ∧
      (∀ t, ‖m t‖ ≤ 1 + ∫ s, gradient s) ∧
      (∫⁻ t, ‖deriv m t‖ₑ ^ 2) ≤ ∫⁻ t, ‖gradient t‖ₑ ^ 2 ∧
      ∀ t, ‖m t - primitive gradient t‖ ≤ η := by
  intro η hη
  have ht : Tendsto (fun n ↦ (∫ s, gradient s) - ∫ s, regularizedGradient n s)
      atTop (𝓝 0) := by
    simpa only [sub_self] using
      integral_regularizedGradient_tendsto.const_sub (∫ s, gradient s)
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hη).exists
  have hc := regularizedGradient_continuous n
  have hi := regularizedGradient_integrable n
  have hd (t : ℝ) : HasDerivAt (primitive (regularizedGradient n)) (regularizedGradient n t) t :=
    primitive_hasDerivAt hi hc.measurable hc.continuousAt
  have heq : deriv (primitive (regularizedGradient n)) = regularizedGradient n :=
    funext (fun t ↦ (hd t).deriv)
  refine ⟨primitive (regularizedGradient n), contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hd t).differentiableAt, heq.symm ▸ hc⟩, ?_, ?_, ?_⟩
  · intro t
    have h := primitive_bounds hi (regularizedGradient_nonneg n) t
    rw [Real.norm_of_nonneg (zero_le_one.trans h.1)]
    exact h.2.trans (add_le_add_right
      (integral_mono_ae hi gradient_integrable (regularizedGradient_le n)) _)
  · rw [heq]
    apply lintegral_mono_ae
    filter_upwards [regularizedGradient_le n] with t ht
    rw [enorm_sq, enorm_sq, Real.norm_of_nonneg (gradient_nonneg t),
      Real.norm_of_nonneg (regularizedGradient_nonneg n t)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (regularizedGradient_nonneg n t) ht _)
  · intro t
    exact (primitive_difference n t).trans hn.le

private lemma primitive_not_locallyLipschitz (d : ℕ) :
    ¬ LocallyLipschitz (fun x : Space d ↦ primitive gradient x.1) := by
  intro h
  obtain ⟨K, V, hV, hKV⟩ := h (0, 0)
  let e : ℝ → Space d := fun t ↦ (t, 0)
  have he : Continuous e := continuous_id.prodMk continuous_const
  have hpre : e ⁻¹' V ∈ 𝓝 (0 : ℝ) := he.continuousAt.preimage_mem_nhds hV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hpre
  have hLip : LipschitzOnWith K (primitive gradient) (Metric.ball 0 r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simpa [e, Prod.dist_eq, max_eq_left dist_nonneg] using
      hKV.dist_le_mul (e s) (hrV hs) (e t) (hrV ht)
  let l := 𝓝[>] (0 : ℝ)
  have hbal : ∀ᶠ t in l, t ∈ Metric.ball 0 r :=
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds _ hr)
  have hhalf : ∀ᶠ t in l, t < (1 / 2 : ℝ) :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
  have hpos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  have hlarge : ∀ᶠ t in l, 2 * ((K : ℝ) + 1) ≤ t ^ (-(1 / 4) : ℝ) :=
    tendsto_atTop.mp (tendsto_rpow_neg_nhdsGT_zero (by norm_num)) _
  obtain ⟨t, htBall, htHalf, htPos, htLarge⟩ := (hbal.and (hhalf.and (hpos.and hlarge))).exists
  have hderiv := primitive_hasDerivAt gradient_integrable gradient_measurable
    (gradient_continuousAt htPos.ne')
  have hle := hderiv.le_of_lipschitzOn (Metric.isOpen_ball.mem_nhds htBall) hLip
  rw [Real.norm_of_nonneg (gradient_nonneg _)] at hle
  have hhalf' : (1 / 2 : ℝ) ≤ 1 - t := by
    apply le_sub_iff_add_le.mpr
    exact (add_le_add_right htHalf.le _).trans_eq (add_halves 1)
  have hg : (K : ℝ) + 1 ≤ gradient t := by
    rw [gradient, abs_of_pos htPos, max_eq_left (le_trans (by norm_num) hhalf')]
    calc
      _ = (2 * ((K : ℝ) + 1)) * (1 / 2) := by ring
      _ ≤ t ^ (-(1 / 4) : ℝ) * (1 - t) :=
        mul_le_mul htLarge hhalf' (by norm_num) (by positivity)
  exact (not_le_of_gt (lt_add_of_pos_right (K : ℝ) zero_lt_one)) (hg.trans hle)

/-- Every positive dimension admits a bounded Sobolev multiplier with no locally Lipschitz
representative. -/
theorem exists_nonLipschitz_multiplier (d : ℕ) :
    ∃ b : Space d → ℝ, (∃ r : ℝ, ∀ x, 1 ≤ b x ∧ b x ≤ r) ∧
      (∀ u : Space d → ℝ, Sobolev u → Sobolev (fun x ↦ b x * u x)) ∧
      ¬ ∃ g : Space d → ℝ, LocallyLipschitz g ∧ b =ᵐ[volume] g := by
  let b : Space d → ℝ := fun x ↦ primitive gradient x.1
  have hcont := primitive_continuous gradient_integrable
  have hb t := primitive_bounds gradient_integrable gradient_nonneg t
  refine ⟨b, ⟨1 + ∫ s, gradient s, fun x ↦ hb x.1⟩, ?_, ?_⟩
  · intro u hu
    exact multiplier_of_approx hcont (fun t ↦ by
      rw [Real.norm_of_nonneg (zero_le_one.trans (hb t).1)]
      exact (hb t).2) gradient_energy_finite primitive_approx hu
  · rintro ⟨g, hg, heq⟩
    have hbg : b = g := Measure.eq_of_ae_eq heq (hcont.comp continuous_fst) hg.continuous
    apply primitive_not_locallyLipschitz d
    change LocallyLipschitz b
    rwa [hbg]

end OMA.S_mo_410654

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410654.main) := by
  intro h
  obtain ⟨b, ⟨r, hbound⟩, hmul, hnot⟩ := OMA.S_mo_410654.exists_nonLipschitz_multiplier 0
  exact hnot (h 0 b ⟨1, r, hbound⟩ hmul)
