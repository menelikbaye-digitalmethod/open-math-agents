import OMAStatements.S_mo_353795
import Mathlib
noncomputable section
open Filter MeasureTheory
open scoped Topology

def OMA.weight : ℂ → ℂ := fun z =>
  if z.im = 0 then ((1 + |(z.re)⁻¹| : ℝ) : ℂ) else 0

theorem OMA.solution : type_of% @OMA.S_mo_353795.main := by
  let ω : ℂ → ℂ := OMA.weight
  let F : ℂ → ℂ := fun z => ω z * Complex.sin (1 * Complex.Gamma z / z) ^ 2
  have hz (z : ℂ) (h : z.im ≠ 0) : F z = 0 := by
    simp [F, ω, OMA.weight, h]
  have hp (x y : ℝ) (hy : y ≠ 0) : F (x + y * Complex.I) = 0 := by
    apply hz
    simpa using hy
  have hm (x y : ℝ) (hy : y ≠ 0) : F (x - y * Complex.I) = 0 := by
    apply hz
    simpa using hy
  have hd (x y : ℝ) : F (x + y * Complex.I) - F (x - y * Complex.I) = 0 := by
    by_cases hy : y = 0
    · simp [hy]
    · simp [hp x y hy, hm x y hy]
  refine ⟨ω, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [ω, OMA.weight, Complex.ofReal_im, if_pos rfl, Complex.ofReal_re]
    constructor
    · rfl
    · change 1 / x < 1 + |x⁻¹|
      have h := le_abs_self x⁻¹
      rw [one_div]
      linarith
  · intro x
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      change 0 = ‖F (x + y * Complex.I)‖ * _
      simp [hp x y hy.ne']
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      change 0 = ‖F (x - y * Complex.I)‖ * _
      simp [hm x y hy.ne']
  · intro x hx
    change IntegrableOn (fun y : ℝ => ‖F (x + y * Complex.I) - F (x - y * Complex.I)‖ * _) _
    simp only [hd, norm_zero, zero_mul]
    exact integrableOn_zero
  · change Tendsto (fun x : ℝ => ∫ y in Set.Ioi (0 : ℝ), ‖F (x + y * Complex.I) - F (x - y * Complex.I)‖ * _) _ _
    simp only [hd, norm_zero, zero_mul, integral_zero]
    exact tendsto_const_nhds
