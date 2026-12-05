import OMAStatements.S_mo_258384
import Mathlib

open OMA.S_mo_258384

theorem OMA.solution : type_of% @OMA.S_mo_258384.main := by
  intro n K F α _ _ _ hα hm x₁ h₁ x₂ h₂ s₁ s₂
  have a := s₁ x₂ h₂
  have b := s₂ x₁ h₁
  have c := hm x₁ h₁ x₂ h₂
  have e : @inner ℝ _ _ (x₁ - x₂) (F x₁ - F x₂)
      = - @inner ℝ _ _ (F x₁) (x₂ - x₁) - @inner ℝ _ _ (F x₂) (x₁ - x₂) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right]
    simp only [real_inner_comm]
    ring
  have hn : 0 ≤ ‖x₁ - x₂‖ ^ 2 := by positivity
  have : ‖x₁ - x₂‖ ^ 2 = 0 := by nlinarith
  have : ‖x₁ - x₂‖ = 0 := by simpa using this
  exact sub_eq_zero.mp (norm_eq_zero.mp this)
