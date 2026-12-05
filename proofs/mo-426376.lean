import OMAStatements.S_mo_426376

/-!
# Recovering the diagonal via a singular phase-space kernel

Source: Guido Li, https://mathoverflow.net/questions/426376.
The shear (v,t) ↦ (v+t,t) preserves volume. Applied to a Schwartz
function it produces a continuous integrable marginal in v. The Fourier
slice identity and Fourier inversion at zero identify the inverse transform
integral on the anti-diagonal with the original diagonal pairing.
-/
open MeasureTheory FourierTransform SchwartzMap OMA.S_mo_426376
open scoped RealInnerProductSpace Topology
noncomputable section
namespace FelixDiag

def antiL : E →L[ℝ] W :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ E).prod (-(ContinuousLinearMap.id ℝ E)))

private theorem less_anti (s : E) : ‖s‖≤‖anti s‖ := WithLp.norm_fst_le E (anti s)

theorem distribution_kernel : ∃ G : 𝓢(Phase,ℂ) →L[ℂ] ℂ, ∀ Φ : 𝓢(Phase,ℂ),
      G Φ = ∫ s : E, Φ (anti s,0) := by
  let L : E →L[ℝ] Phase := antiL.prod 0
  have hl : ∃ (k : ℕ) (C : ℝ), ∀ s, ‖s‖ ≤ C*(1+‖L s‖)^k := by
    refine ⟨1,1,fun s => ?_⟩
    have h : ‖s‖≤‖L s‖ := (less_anti s).trans (norm_fst_le (L s))
    simpa using h.trans (by linarith : ‖L s‖ ≤ 1+‖L s‖)
  refine ⟨(SchwartzMap.integralCLM ℂ volume).comp (SchwartzMap.compCLM ℂ L.hasTemperateGrowth hl),?_⟩
  intro Φ
  rfl

def shear (p : E × E) : W := WithLp.toLp 2 (p.1+p.2,p.2)

private theorem shear_mp : MeasurePreserving shear volume volume :=
  (WithLp.volume_preserving_toLp E E).comp (measurePreserving_add_prod volume volume)

private theorem shear_cont : Continuous shear :=
  (WithLp.prod_continuous_toLp 2 E E).comp ((continuous_fst.add continuous_snd).prodMk continuous_snd)

def marginal (h : 𝓢(W,ℂ)) (v : E) : ℂ := ∫ t : E, h (shear (v,t))

private theorem bound_exists (h : 𝓢(W,ℂ)) :
    ∃ C : ℝ, ∀ z : W, ∀ t : E, ‖t‖ ≤ ‖z‖ → ‖h z‖ ≤ (1+‖t‖)^ (-(3:ℝ))*C := by
  let C := 2^(3:ℕ)*((Finset.Iic (3,0):Finset (ℕ×ℕ)).sup
      (fun p => SchwartzMap.seminorm ℝ p.1 p.2) h)
  refine ⟨C, fun z t ht => ?_⟩
  rw [Real.rpow_neg (by positivity),←div_eq_inv_mul,le_div_iff₀' (by positivity)]
  norm_num [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  have hC : (1+‖z‖)^3*‖h z‖≤C := by
    simpa [C] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(3,0)) (k:=3) (n:=0)
      le_rfl le_rfl h z
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)).trans hC

private theorem weight_int : Integrable (fun t : E => (1+‖t‖)^(-(3:ℝ))) :=
  integrable_one_add_norm (by norm_num : (Module.finrank ℝ E : ℝ) < 3)

private theorem marginal_cont (h : 𝓢(W,ℂ)) : ContinuousAt (marginal h) 0 := by
  obtain ⟨C,hC⟩ := bound_exists h
  apply continuousAt_of_dominated (bound:=fun t : E => (1+‖t‖)^(-(3:ℝ))*C)
  · exact .of_forall fun v => (h.continuous.comp (shear_cont.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · exact .of_forall fun v => .of_forall fun t => hC _ _ (WithLp.norm_snd_le E (shear (v,t)))
  · exact weight_int.mul_const C
  · exact .of_forall fun t => (h.continuous.comp (shear_cont.comp
      (continuous_id.prodMk continuous_const))).continuousAt

private theorem marginal_int (h : 𝓢(W,ℂ)) : Integrable (marginal h) :=
  (show Integrable (fun p => h (shear p)) (volume.prod volume) from
    (shear_mp.integrable_comp h.integrable.aestronglyMeasurable).mpr h.integrable).integral_prod_left

private theorem inverse_slice (h : 𝓢(W,ℂ)) (s : E) :
    𝓕⁻ (marginal h) s = 𝓕⁻ (h : W → ℂ) (anti s) := by
  let f (z : W) := Real.fourierChar (inner ℝ z (anti s)) • h z
  have hf : Integrable f := by
    apply (h.integrable (μ:=volume)).norm.mono' (show Continuous f by dsimp [f]; fun_prop).aestronglyMeasurable
    exact .of_forall fun z => by simp [f]
  have he : (∫ p : E×E, f (shear p)) = ∫ z : W, f z := by
    rw [←shear_mp.map_eq,integral_map shear_mp.measurable.aemeasurable]
    rw [shear_mp.map_eq]
    exact hf.aestronglyMeasurable
  rw [Real.fourierInv_eq,Real.fourierInv_eq,←he,Measure.volume_eq_prod,
      integral_prod (fun p => f (shear p)) ((shear_mp.integrable_comp hf.aestronglyMeasurable).mpr hf)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  change Real.fourierChar _ • (∫ t, h (shear (v,t))) = _
  rw [Circle.smul_def,←integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp [f,shear,anti,WithLp.prod_inner_apply,inner_add_left,Circle.smul_def]

theorem trace_inverse (h : 𝓢(W,ℂ)) :
    (∫ s : E, 𝓕⁻ (h : W → ℂ) (anti s)) = ∫ t : E, h (diag t) := by
  have he : 𝓕⁻ (marginal h) = fun s => (𝓕⁻ h : 𝓢(W,ℂ)) (anti s) :=
    funext fun s => (inverse_slice h s).trans (congrFun (SchwartzMap.fourierInv_coe h).symm _)
  have hfi : Integrable (𝓕⁻ (marginal h)) := by
    rw [he]
    have hl : ∃ (k : ℕ) (C : ℝ), ∀ s, ‖s‖ ≤ C*(1+‖antiL s‖)^k :=
      ⟨1,1,fun s => by simpa [show antiL s=anti s from rfl] using
         (less_anti s).trans (by linarith : ‖anti s‖ ≤ 1+‖anti s‖)⟩
    exact (SchwartzMap.compCLM ℂ antiL.hasTemperateGrowth hl (𝓕⁻ h)).integrable
  have hft : Integrable (𝓕 (marginal h)) := by
    simpa only [Real.fourierInv_eq_fourier_neg,neg_neg] using hfi.comp_neg
  have ht := (marginal_int h).fourier_fourierInv_eq hft (marginal_cont h)
  simpa [marginal,shear,diag] using (show (∫ s : E, 𝓕⁻ (h : W→ℂ) (anti s)) = marginal h 0 by
      simpa [Real.fourier_eq,inverse_slice] using ht)

end FelixDiag

open FelixDiag

theorem OMA.solution : type_of% @OMA.S_mo_426376.main := by
  refine ⟨distribution_kernel,fun f g => ?_⟩
  let h := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) f
    (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap g)
  have hv : (h : W → ℂ) = fun y => f y * star (g y) := rfl
  simpa [ambiguity,hv] using trace_inverse h
