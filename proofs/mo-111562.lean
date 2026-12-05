import OMAStatements.S_mo_111562
import Mathlib
open OMA.S_mo_111562

theorem OMA.solution : type_of% @OMA.S_mo_111562.main := by
  constructor
  · apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
    · exact ⟨0, ⟨0, ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩⟩
    · rintro _ ⟨t, ⟨⟨hl, hu⟩, -⟩, rfl⟩
      simpa [Real.norm_eq_abs] using abs_le.mpr ⟨le_of_lt hl, le_of_lt hu⟩
    · intro b hb
      let t := (max b 0 + 1/4)/2
      have h : max b 0 < (1/4:ℝ) := max_lt hb (by norm_num)
      have h₁ : 0 ≤ t := by dsimp [t]; positivity
      have h₂ : t < 1/4 := by dsimp [t]; linarith
      refine ⟨‖t - 0‖, ⟨t, ⟨⟨by linarith, h₂⟩, ?_⟩, rfl⟩, ?_⟩
      · rw [sub_zero, abs_of_nonneg h₁]; linarith
      · rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg h₁]; dsimp [t]; linarith [le_max_left b (0:ℝ)]
  · intro a ha
    obtain ⟨hal,hau⟩ := ha
    refine ⟨fun t => ![(a-t)/2, 1-a, (a+t)/2], ?_, ?_⟩
    · intro θ hθ
      obtain ⟨hl,hu⟩ := hθ
      constructor
      · intro i
        fin_cases i
        · refine ⟨by dsimp; linarith, ?_, ?_⟩
          · simp [y,abs_le]; constructor <;> linarith
          · change DifferentiableAt ℝ (fun t : ℝ => (a-t)/2) θ
            fun_prop
        · refine ⟨by dsimp; linarith, ?_, ?_⟩
          · simp [y,abs_le]; constructor <;> linarith
          · exact differentiableAt_const _
        · refine ⟨by dsimp; linarith, ?_, ?_⟩
          · simp [y,abs_le]; constructor <;> linarith
          · change DifferentiableAt ℝ (fun t : ℝ => (a+t)/2) θ
            fun_prop
      · constructor
        · simp [Fin.sum_univ_three]; ring
        · simp [Fin.sum_univ_three,y]; ring
    · have h₁ : HasDerivAt (fun t : ℝ => (a-t)/2) ((0-1)/2) 0 := ((hasDerivAt_const 0 a).sub (hasDerivAt_id' 0)).div_const 2
      have h₂ : HasDerivAt (fun t : ℝ => (a+t)/2) ((0+1)/2) 0 := ((hasDerivAt_const 0 a).add (hasDerivAt_id' 0)).div_const 2
      simp [Fin.sum_univ_three,h₁.deriv,h₂.deriv]
      field_simp [show a ≠ 0 by linarith] <;> ring
