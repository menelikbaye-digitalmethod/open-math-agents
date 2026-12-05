import OMAStatements.S_mo_330789
import Mathlib

open OMA.S_mo_330789 MeasureTheory Set Filter

private theorem best_iff (u f : ℝ → ℝ) (humeas : AEStronglyMeasurable u μ)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) (_hf : Density f) :
    Best u f ↔ ∀ᵐ x ∂μ, u x ≤ value u f := by
  have huI : Integrable u μ := by
    simpa using (integrable_const (μ := μ) (1:ℝ)).bdd_mul humeas hu
  constructor
  · intro h
    apply ae_le_of_forall_setIntegral_le huI (integrable_const _)
    intro s hs hfin
    by_cases hzero : μ s = 0
    · simp [Measure.restrict_eq_zero.mpr hzero]
    have hm : 0 < μ.real s := ENNReal.toReal_pos hzero hfin.ne
    let g := s.indicator (fun _ : ℝ => (μ.real s)⁻¹)
    have hg : Density g := by
      refine ⟨(integrable_const _).indicator hs, ae_of_all _ (fun x => ?_), ?_⟩
      · by_cases hx : x ∈ s <;> simp [g,hx]
      · rw [show (∫ x, g x ∂μ) = _ from integral_indicator hs, setIntegral_const]
        exact mul_inv_cancel₀ hm.ne'
    have he : value u g = (∫ x in s, u x ∂μ) / μ.real s := by
      have eq : (fun x => u x * g x) = s.indicator (fun x => u x / μ.real s) := by
        funext x; by_cases hx : x ∈ s <;> simp [g, hx, div_eq_mul_inv]
      rw [value, eq, integral_indicator hs, integral_div]
    have hh := h g hg
    rw [he, div_le_iff₀ hm] at hh
    simpa [mul_comm] using hh
  · intro h g hg
    calc
      value u g ≤ ∫ x, value u f * g x ∂μ := integral_mono_ae (hg.1.bdd_mul humeas hu)
        (hg.1.const_mul _) (by filter_upwards [h,hg.2.1] with x hx hx'; exact mul_le_mul_of_nonneg_right hx hx')
      _ = value u f := by rw [integral_const_mul, hg.2.2, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_330789.main := by
  refine ⟨best_iff, ?_⟩
  rintro ⟨f,g,hf,hg,hbest,_⟩
  have hi : (fun x : ℝ => ∫ y, x*g y ∂μ) = id := by
    funext x; simp [integral_const_mul,hg.2.2]
  rw [hi] at hbest
  have hbound : ∀ᵐ x : ℝ ∂μ, ‖id x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (α := ℝ) (a := 0) (b := 1))] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1.le] using hx.2.le
  have hle := (best_iff id f measurable_id.aestronglyMeasurable hbound hf).mp hbest
  let m := value id f
  have hprod : Integrable (fun x : ℝ => x * f x) μ :=
    hf.1.bdd_mul measurable_id.aestronglyMeasurable hbound
  have hgap : 0 ≤ᵐ[μ] (fun x : ℝ => m*f x - x*f x) := by
    filter_upwards [hle,hf.2.1] with x hx hx'
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hx hx')
  have hint : (∫ x : ℝ, (m*f x - x*f x) ∂μ) = 0 := by
    rw [integral_sub (hf.1.const_mul m) hprod, integral_const_mul, hf.2.2, mul_one]
    exact sub_self m
  have hz := (integral_eq_zero_iff_of_nonneg_ae hgap ((hf.1.const_mul m).sub hprod)).mp hint
  have hnull : ∀ᵐ x : ℝ ∂μ, x ≠ m := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := μ) m)
  have hfzero : f =ᵐ[μ] (fun _ => 0) := by
    filter_upwards [hz,hnull] with x hxx hx
    change m*f x-x*f x=0 at hxx
    rw [← sub_mul] at hxx
    exact (mul_eq_zero.mp hxx).resolve_left (sub_ne_zero.mpr hx.symm)
  have hI := integral_congr_ae hfzero
  simp [hf.2.2] at hI
