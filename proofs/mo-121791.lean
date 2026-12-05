import OMAStatements.S_mo_121791
import Mathlib
open OMA.S_mo_121791
theorem OMA.solution : type_of% @OMA.S_mo_121791.main := by
  intro Y _ _ A _ fac K dual _ _ c hc little T ha
  obtain ⟨hn,hi⟩ := fac A Y K c (dual A) hc T ha
  refine ⟨hn,?_⟩
  by_cases hz : T = 0
  · obtain ⟨r,H,i,j,k,B,D,h,_⟩ := hn
    obtain ⟨f,g,hf,hg,hh⟩ := little H B
    exact ⟨f,g,hf,hg,by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  have hl : sInf (costs T) < ((2*K*c)^((3:ℝ)/2) + 1) * ‖T‖ := by linarith
  obtain ⟨r,hr,hrl⟩ := exists_lt_of_csInf_lt hn hl
  obtain ⟨H,i,j,k,B,D,ht,he⟩ := hr
  obtain ⟨f,g,hf,hg,hh⟩ := little H B
  refine ⟨f,g,hf,hg,fun x => ?_⟩
  calc
    ‖T x‖ = ‖D (B x)‖ := by rw [ht]; rfl
    _ ≤ ‖D‖ * ‖B x‖ := D.le_opNorm _
    _ ≤ ‖D‖ * (‖B‖ * weight f g x) := mul_le_mul_of_nonneg_left (hh x) (norm_nonneg _)
    _ = r * weight f g x := by rw [he,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hrl.le (Real.sqrt_nonneg _)
