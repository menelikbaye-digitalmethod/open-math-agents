import OMAStatements.S_mo_247669
import Mathlib
open OMA.S_mo_247669 MeasureTheory Set
open scoped ContDiff
private def b : ContDiffBump (3 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
private def c : ContDiffBump ((0,0) : ℝ × ℝ) := ⟨1,2,by norm_num,by norm_num⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247669.main) := by
  intro H
  let a := fun z : (ℝ × ℝ) × ℝ => c z.1 * b z.2
  let F := fun y : ℝ × ℝ => c y * (∫ t, b t)
  have ha : Test a := by
    refine ⟨(c.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd), ?_⟩
    apply HasCompactSupport.intro (c.hasCompactSupport.prod b.hasCompactSupport)
    intro z hz
    by_cases h : z.1 ∈ tsupport c
    · have h' : z.2 ∉ tsupport b := fun ht => hz ⟨h,ht⟩
      simp [a, image_eq_zero_of_notMem_tsupport h']
    · simp [a, image_eq_zero_of_notMem_tsupport h]
  have hF : Test F := ⟨c.contDiff.mul contDiff_const,c.hasCompactSupport.mul_right⟩
  have hz := H a F ha hF (by
    intro p hp
    have hi := (ha.1.continuous.mul (hp.1.continuous.comp continuous_fst)).integrable_of_hasCompactSupport (μ := volume) ha.2.mul_right
    change Integrable (fun z => a z * p z.1) (volume.prod volume) at hi
    rw [Measure.volume_eq_prod (ℝ × ℝ) ℝ, integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with y
    simp [a,F,mul_assoc, integral_const_mul, integral_mul_const]) (by
    intro q _
    have h : b 0 = 0 := b.zero_of_le_dist (by norm_num [b, Real.dist_eq])
    simp [a,h]) 0
  have hb : 0 < ∫ t, b t := b.integral_pos
  have hc : c (0,0) = 1 := c.one_of_mem_closedBall (by simp [c])
  exact hb.ne' (by simpa [F,hc] using hz)
