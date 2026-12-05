import OMAStatements.S_mo_227080

namespace OMA.S_mo_227080

open Metric

private noncomputable def holomorphicKernel (z : ℂ) : ℂ :=
  (1-z/2)/(1+z/2)

private theorem denominator_ne (z : ℂ) (hz : ‖z‖ ≤ 1) : 1 + z/2 ≠ 0 := by
  intro h
  have he : z = -2 := by linear_combination 2*h
  norm_num [he] at hz

private theorem average_four_fifths : kernelAverage (4/5) = 5/3 := by
  have hh : InnerProductSpace.HarmonicOnNhd (fun z => (holomorphicKernel z).re)
      (closedBall (0 : ℂ) |(1 : ℝ)|) := by
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa only [abs_one, mem_closedBall, dist_zero_right] using hz
    have hden := denominator_ne z hz'
    have ha : AnalyticAt ℂ holomorphicKernel z := by
      unfold holomorphicKernel
      fun_prop (disch := exact hden)
    exact ha.harmonicAt_re
  have hav := hh.circleAverage_eq
  have hs : Set.EqOn (fun z : ℂ => (1 + (4/5 : ℝ)*z.re)⁻¹)
      (fun z => (5/3 : ℝ) * (holomorphicKernel z).re) (sphere 0 |(1 : ℝ)|) := by
    intro z hz
    have hn : ‖z‖ = 1 := by simpa only [abs_one, mem_sphere, dist_zero_right] using hz
    have hc : z.re^2+z.im^2=1 := by
      have hh := Complex.normSq_eq_norm_sq z
      rw [hn] at hh
      simp only [Complex.normSq_apply, one_pow] at hh
      nlinarith only [hh]
    have hr : -1 ≤ z.re := by
      have he := Complex.abs_re_le_norm z
      rw [hn] at he
      exact (abs_le.mp he).1
    have hd : Complex.normSq (1+z/2) = 5/4+z.re := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im, zero_add]
      nlinarith only [hc]
    have he : (holomorphicKernel z).re = (3/4)/(5/4+z.re) := by
      unfold holomorphicKernel
      rw [Complex.div_re, hd]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        zero_sub, zero_add]
      rw [← add_div]
      congr 1
      nlinarith only [hc]
    change (1+(4/5 : ℝ)*z.re)⁻¹ = (5/3 : ℝ)*(holomorphicKernel z).re
    rw [he]
    have hn₁ : 0 < 5/4+z.re := by linarith
    have hn₂ : 0 < 1+(4/5 : ℝ)*z.re := by linarith
    field_simp
  unfold kernelAverage
  rw [Real.circleAverage_congr_sphere hs]
  change Real.circleAverage (fun z => (5/3 : ℝ) • (holomorphicKernel z).re) 0 1 = 5/3
  rw [Real.circleAverage_fun_smul, hav]
  norm_num [holomorphicKernel]

end OMA.S_mo_227080

open Metric OMA.S_mo_227080 in
theorem OMA.solution : type_of% @OMA.S_mo_227080.main := by
  have hzero : kernelAverage 0 = 1 := by
    simp [kernelAverage, Real.circleAverage_const]
  refine ⟨fun d => ?_, ?_⟩
  · simp [step, hzero]
  let x : State := (-297/505,4/5)
  let y : State := (-36/65,4/5)
  let p : State := (-35937/57065,43234/57065)
  let q : State := (-81/130,46/65)
  have hx : Real.sqrt (determinantFactor x) = 12/101 := by
    rw [show determinantFactor x = (12/101 : ℝ)^2 by norm_num [x,determinantFactor],
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num)]
  have hy : Real.sqrt (determinantFactor y) = 3/13 := by
    rw [show determinantFactor y = (3/13 : ℝ)^2 by norm_num [y,determinantFactor],
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num)]
  have hp : step x = p := by
    unfold step
    rw [hx, show x.2 = 4/5 from rfl, average_four_fifths]
    norm_num [x,p]
  have hq : step y = q := by
    unfold step
    rw [hy, show y.2 = 4/5 from rfl, average_four_fifths]
    norm_num [y,q]
  refine ⟨x,y,?_,?_,?_,?_,?_,?_⟩
  · norm_num [determinantFactor,x]
  · norm_num [determinantFactor,y]
  · norm_num [hp,determinantFactor,p]
  · norm_num [hq,determinantFactor,q]
  · rw [hp,hq]
    norm_num [determinantFactor,x,y,p,q]
  · rw [hp,hq]
    norm_num [distIndicator,determinantFactor,x,y,p,q]
