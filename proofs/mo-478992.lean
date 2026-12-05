-- Problem: mo-478992
-- Author: darad124
-- Source: https://mathoverflow.net/questions/478992
import OMAStatements.S_mo_478992
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open Set MeasureTheory Filter ProbabilityTheory
open scoped NNReal
open OMA.S_mo_478992

private noncomputable def weight (t : ℝ) : ℝ := (Real.sqrt t)⁻¹

private noncomputable def diffusion (t x : ℝ) : ℝ := weight t * x

private lemma weight_nonneg (t : ℝ) : 0 ≤ weight t :=
  inv_nonneg.mpr (Real.sqrt_nonneg t)

private lemma weight_measurable : Measurable weight :=
  Real.continuous_sqrt.measurable.inv

private lemma weight_integrable : IntegrableInTime weight := by
  intro T hT
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (Ioo 0 T) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr (by norm_num)
  refine hi.congr_fun ?_ measurableSet_Ioo
  intro t ht
  change t ^ (-(1 / 2) : ℝ) = weight t
  rw [weight, Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le]

private lemma diffusion_no_initial_path (X : ℝ → ℝ) (hX : Continuous X) (h0 : X 0 = 1)
    (T : ℝ) (hT : 0 < T) : ¬ IntegrableOn (fun t => (diffusion t (X t)) ^ 2) (Ioo 0 T) := by
  intro hi
  obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousAt_iff.mp (hX.continuousAt (x := 0))
    (1 / 2) (by norm_num)
  let τ := min T δ
  have hτ : 0 < τ := lt_min hT hδ
  have hgate : Ioo (0 : ℝ) τ ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl (min_le_left _ _)
  have hsmall : IntegrableOn (fun t : ℝ => (1 / 4) * t⁻¹) (Ioo 0 τ) := by
    refine (hi.mono_set hgate).mono'
      ((measurable_const : Measurable (fun _ : ℝ => (1 / 4 : ℝ))).mul
        measurable_id.inv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htδ : t < δ := ht.2.trans_le (min_le_right _ _)
    have hd : dist t 0 < δ := by simpa [Real.dist_eq, abs_of_pos ht.1] using htδ
    have hnear := hlocal hd
    rw [Real.dist_eq, h0, abs_lt] at hnear
    have hhalf : 1 / 2 ≤ X t := by linarith [hnear.1]
    have hsq : 1 / 4 ≤ X t ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ X t - 1 / 2 by linarith)
        (show 0 ≤ X t + 1 / 2 by linarith)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr ht.1.le)), diffusion, mul_pow, weight,
      inv_pow, Real.sq_sqrt ht.1.le]
    calc
      1 / 4 * t⁻¹ = t⁻¹ * (1 / 4) := mul_comm _ _
      _ ≤ t⁻¹ * X t ^ 2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr ht.1.le)
  have hrpow : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 τ) := by
    have h4 := hsmall.const_mul 4
    have heq : (fun t : ℝ => t ^ (-1 : ℝ)) = fun t => 4 * (1 / 4 * t⁻¹) := by
      funext t
      rw [Real.rpow_neg_one]
      ring
    simpa [heq, IntegrableOn] using h4
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hτ).mp hrpow)

private lemma continuous_coordinate (i : Fin 1) : Continuous (fun x : State 1 => x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) i

private lemma norm_state_one (x : State 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma diffusion_sq_one (a : Diffusion 1) : diffusionSq a = (a 0 0) ^ 2 := by
  simp [diffusionSq]

private lemma diffusion_norm_one (a : Diffusion 1) : diffusionNorm a = |a 0 0| := by
  rw [diffusionNorm, diffusion_sq_one, Real.sqrt_sq_eq_abs]

private noncomputable def zeroDrift (_ : ℝ) (_ : State 1) : State 1 := 0

private noncomputable def singularDiffusion (t : ℝ) (x : State 1) : Diffusion 1 :=
  fun _ _ => diffusion t (x 0)

private noncomputable def initialState : State 1 := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))

private lemma no_weak_solution : ¬ HasWeakLocalSolution zeroDrift singularDiffusion initialState := by
  rintro ⟨Ω, mΩ, P, hP, F, X, τ, _, _, hpaths, hintegrable, _, _⟩
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure P := hP
  have hi : ∀ᵐ ω ∂P, ∀ n : ℕ,
      IntegrableOn (fun t => diffusionSq (singularDiffusion t (X t.toNNReal ω)))
        (Ioo 0 (↑(min 1 (τ n ω)) : ℝ)) :=
    ae_all_iff.mpr fun n => (hintegrable n 1).mono (fun _ h => h.2)
  have hgood := hpaths.and hi
  obtain ⟨ω, ⟨hinit, _, ⟨n, hn⟩, hcont⟩, hint⟩ := hgood.exists
  let Y : ℝ → ℝ := fun t => X (min t.toNNReal (τ n ω)) ω 0
  have hY : Continuous Y :=
    (continuous_coordinate 0).comp ((hcont n).comp continuous_real_toNNReal)
  have hy0 : Y 0 = 1 := by
    change X (min (Real.toNNReal 0) (τ n ω)) ω 0 = 1
    simp [hinit, initialState, PiLp.toLp_apply]
  let T : ℝ := ↑(min 1 (τ n ω))
  have hT : 0 < T := by
    exact_mod_cast (lt_min (by norm_num : (0 : ℝ≥0) < 1) hn)
  apply diffusion_no_initial_path Y hY hy0 T hT
  refine (hint n).congr_fun ?_ measurableSet_Ioo
  intro t ht
  change diffusionSq (singularDiffusion t (X t.toNNReal ω)) = (diffusion t (Y t)) ^ 2
  rw [diffusion_sq_one, singularDiffusion]
  change (diffusion t (X t.toNNReal ω 0)) ^ 2 =
    (diffusion t (X (min t.toNNReal (τ n ω)) ω 0)) ^ 2
  have hle : t.toNNReal ≤ τ n ω := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ ht.1.le]
    have hb : t < T := ht.2
    exact hb.le.trans (by exact_mod_cast (min_le_right (1 : ℝ≥0) (τ n ω)))
  rw [min_eq_left hle]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478992.main) := by
  intro hmain
  have hm : Measurable (Function.uncurry singularDiffusion) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    change Measurable (fun p : ℝ × State 1 => weight p.1 * p.2 0)
    exact (weight_measurable.comp measurable_fst).mul
      ((continuous_coordinate 0).measurable.comp measurable_snd)
  have hc (t : ℝ) : Continuous (singularDiffusion t) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun x : State 1 => weight t * x 0)
    exact continuous_const.mul (continuous_coordinate 0)
  have hbase : IntegrableInTime
      (fun t => ‖zeroDrift t 0‖ + diffusionSq (singularDiffusion t 0)) := by
    simp [zeroDrift, singularDiffusion, diffusion_sq_one, diffusion, IntegrableInTime]
  have hg (R : ℝ) (_ : 0 < R) : ∃ bound : ℝ → ℝ, IntegrableInTime bound ∧
      ∀ t ≥ 0, ∀ x, ‖x‖ ≤ R → ‖zeroDrift t x‖ + diffusionNorm (singularDiffusion t x) ≤ bound t := by
    refine ⟨fun t => R * weight t, fun T hT => (weight_integrable T hT).const_mul R, ?_⟩
    intro t _ x hx
    change ‖(0 : State 1)‖ + diffusionNorm (singularDiffusion t x) ≤ R * weight t
    rw [norm_zero, zero_add, diffusion_norm_one, singularDiffusion, diffusion, abs_mul,
      abs_of_nonneg (weight_nonneg t), mul_comm R, norm_state_one] at *
    exact mul_le_mul_of_nonneg_left hx (weight_nonneg t)
  have hl : ∃ L : ℝ → ℝ, IntegrableInTime L ∧ ∀ t ≥ 0, ∀ x y,
      ‖zeroDrift t x - zeroDrift t y‖ +
        diffusionNorm (singularDiffusion t x - singularDiffusion t y) ≤ L t * ‖x - y‖ := by
    refine ⟨weight, weight_integrable, ?_⟩
    intro t _ x y
    rw [zeroDrift, zeroDrift, sub_self, norm_zero, zero_add, diffusion_norm_one, norm_state_one]
    change |weight t * x 0 - weight t * y 0| ≤ weight t * |x 0 - y 0|
    rw [← mul_sub, abs_mul, abs_of_nonneg (weight_nonneg t)]
  exact no_weak_solution (hmain 1 (by decide) zeroDrift singularDiffusion
    measurable_const hm (fun _ => continuous_const) hc hbase hg hl initialState)
