import OMAStatements.S_mo_355560

open MeasureTheory Set
open scoped ContDiff Laplacian

namespace OMA.HeatIntegral

noncomputable def profile (x : ℝ) : ℝ := ∫ y in 0..x, Real.arctan y

theorem hasDerivAt_profile (x : ℝ) :
    HasDerivAt profile (Real.arctan x) x := by
  exact intervalIntegral.integral_hasDerivAt_right
    (Real.continuous_arctan.intervalIntegrable 0 x)
    Real.continuous_arctan.stronglyMeasurable.stronglyMeasurableAtFilter
    Real.continuous_arctan.continuousAt

theorem deriv_profile : deriv profile = Real.arctan :=
  funext fun x => (hasDerivAt_profile x).deriv

theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  rw [contDiff_infty_iff_deriv, deriv_profile]
  exact ⟨fun x => (hasDerivAt_profile x).differentiableAt, Real.contDiff_arctan⟩

theorem laplacian_profile (x : ℝ) : (Δ profile) x = (1 + x ^ 2)⁻¹ := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    show (2 : ℕ) = (0 + 1) + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, deriv_profile]
  exact (Real.hasDerivAt_arctan' x).deriv

end OMA.HeatIntegral

open OMA.HeatIntegral

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355560.main) := by
  intro claim
  let g : ℝ → ℝ := fun x => (1 + x ^ 2)⁻¹
  let u : ℝ → ℝ → ℝ := fun t x => t * profile x
  let f : ℝ → ℝ → ℝ := fun t x => profile x - t * g x
  let φ : ℝ → ℝ := fun _ => 1
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.add (contDiff_id.pow 2)).inv fun x => by positivity
  have hu : ContDiff ℝ ∞ (Function.uncurry u) :=
    contDiff_fst.mul (contDiff_profile.comp contDiff_snd)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    (contDiff_profile.comp contDiff_snd).sub (contDiff_fst.mul (hg.comp contDiff_snd))
  have hlap (t x : ℝ) : (Δ (u t)) x = t * g x := by
    change (Δ (t • profile)) x = t * g x
    have htwo : ContDiff ℝ 2 profile :=
      contDiff_profile.of_le (WithTop.coe_le_coe.mpr le_top)
    rw [InnerProductSpace.laplacian_smul t htwo.contDiffAt, laplacian_profile]
    rfl
  have hpde (t x : ℝ) :
      HasDerivAt (fun s => u s x) (f t x + (Δ (u t)) x) t := by
    rw [hlap, show f t x + t * g x = profile x from sub_add_cancel _ _]
    simpa [u] using (hasDerivAt_id t).mul_const (profile x)
  have hval (t x : ℝ) : φ (f t x) * (-(Δ (u t)) x) = -(t * g x) := by
    simp [hlap, φ]
  have hi (t : ℝ) :
      Integrable (fun x => φ (f t x) * (-(Δ (u t)) x)) volume := by
    simp only [hval]
    exact (integrable_inv_one_add_sq.const_mul t).neg
  have hinner (t : ℝ) :
      (∫ x, φ (f t x) * (-(Δ (u t)) x)) = -(t * Real.pi) := by
    simp only [hval, integral_neg, integral_const_mul, g, integral_univ_inv_one_add_sq]
  have ht :
      IntervalIntegrable (fun t => ∫ x, φ (f t x) * (-(Δ (u t)) x)) volume 0 1 := by
    simp only [hinner]
    exact (continuous_id.mul continuous_const).neg.intervalIntegrable 0 1
  have hnonneg := @claim ℝ _ _ _ _ _ volume _ 1 u f φ (by norm_num) hu hf
    contDiff_const (fun _ _ _ => le_rfl) (by simp [u]) (fun t _ x => hpde t x)
    (fun t _ => hi t) ht
  simp only [hinner, intervalIntegral.integral_neg, intervalIntegral.integral_mul_const,
    integral_id] at hnonneg
  norm_num at hnonneg
  linarith [Real.pi_pos]
