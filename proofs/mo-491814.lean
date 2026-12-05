import OMAStatements.S_mo_491814
import Mathlib

namespace OMA.S_mo_491814
open Real
private theorem pos_width {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ cos θ) (hs : 0 ≤ sin θ) : width a b θ = a * cos θ + b * sin θ := by
  have top : IsGreatest (projected a b θ) (a * cos θ + b * sin θ) := by
    constructor
    · exact ⟨(a,b), ⟨⟨ha,le_rfl⟩,⟨hb,le_rfl⟩⟩,rfl⟩
    · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact add_le_add (mul_le_mul_of_nonneg_right hx.2 hc) (mul_le_mul_of_nonneg_right hy.2 hs)
  have bot : IsLeast (projected a b θ) 0 := by
    constructor
    · exact ⟨(0,0), ⟨⟨le_rfl,ha⟩,⟨le_rfl,hb⟩⟩, by simp⟩
    · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact add_nonneg (mul_nonneg hx.1 hc) (mul_nonneg hy.1 hs)
  simp [width, top.csSup_eq, bot.csInf_eq]
private theorem neg_width {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : cos θ ≤ 0) (hs : 0 ≤ sin θ) : width a b θ = b * sin θ - a * cos θ := by
  have top : IsGreatest (projected a b θ) (b * sin θ) := by
    constructor
    · exact ⟨(0,b), ⟨⟨le_rfl,ha⟩,⟨hb,le_rfl⟩⟩, by simp⟩
    · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact add_le_of_nonpos_of_le (mul_nonpos_of_nonneg_of_nonpos hx.1 hc) (mul_le_mul_of_nonneg_right hy.2 hs)
  have bot : IsLeast (projected a b θ) (a * cos θ) := by
    constructor
    · exact ⟨(a,0), ⟨⟨ha,le_rfl⟩,⟨le_rfl,hb⟩⟩, by simp⟩
    · rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonpos_right hx.2 hc) (mul_nonneg hy.1 hs)
  simp [width, top.csSup_eq, bot.csInf_eq]
end OMA.S_mo_491814
open Real OMA.S_mo_491814

theorem OMA.solution : type_of% @OMA.S_mo_491814.main := by
  intro a b ha hb
  have hp := pi_pos
  have eq₁ : Set.EqOn (width a b) (fun θ => a * cos θ + b * sin θ) (Set.uIcc 0 (π/2)) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro θ h
    obtain ⟨h1,h2⟩ := h
    apply pos_width ha.le hb.le (cos_nonneg_of_mem_Icc ⟨by linarith,h2⟩) (sin_nonneg_of_mem_Icc ⟨h1,by linarith⟩)
  have eq₂ : Set.EqOn (width a b) (fun θ => b * sin θ - a * cos θ) (Set.uIcc (π/2) π) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro θ h
    obtain ⟨h1,h2⟩ := h
    apply neg_width ha.le hb.le (cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)) (sin_nonneg_of_mem_Icc ⟨by linarith,h2⟩)
  have hi₁ : IntervalIntegrable (width a b) MeasureTheory.volume 0 (π/2) := (Continuous.intervalIntegrable (by fun_prop : Continuous (fun θ : ℝ => a * cos θ + b * sin θ)) ..).congr (eq₁.symm.mono Set.uIoc_subset_uIcc)
  have hi₂ : IntervalIntegrable (width a b) MeasureTheory.volume (π/2) π := (Continuous.intervalIntegrable (by fun_prop : Continuous (fun θ : ℝ => b * sin θ - a * cos θ)) ..).congr (eq₂.symm.mono Set.uIoc_subset_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, intervalIntegral.integral_congr eq₁, intervalIntegral.integral_congr eq₂, intervalIntegral.integral_add, intervalIntegral.integral_sub] <;> try apply Continuous.intervalIntegrable <;> try fun_prop
  simp [intervalIntegral.integral_const_mul, integral_cos, integral_sin]
  <;> ring
