import OMAStatements.S_mo_319399
import Mathlib

open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_319399.main := by
  refine ⟨?_, ?_⟩
  · intro K f lam hint
    constructor
    · intro h x hx
      have h4 := hint x hx
      have ha : IntervalIntegrable (fun s => K s x * f s) volume 0 1 :=
        h4.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                        exact Icc_subset_Icc le_rfl (by norm_num))
      have hb : IntervalIntegrable (fun s => K s x * f s) volume 1 4 :=
        h4.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                        exact Icc_subset_Icc (by norm_num) le_rfl)
      have hs := intervalIntegral.integral_add_adjacent_intervals ha hb
      have := h x hx
      rw [← hs] at this
      linarith
    · intro h x hx
      have h4 := hint x hx
      have ha : IntervalIntegrable (fun s => K s x * f s) volume 0 1 :=
        h4.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                        exact Icc_subset_Icc le_rfl (by norm_num))
      have hb : IntervalIntegrable (fun s => K s x * f s) volume 1 4 :=
        h4.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                        exact Icc_subset_Icc (by norm_num) le_rfl)
      have hs := intervalIntegral.integral_add_adjacent_intervals ha hb
      have := h x hx
      rw [← hs]
      linarith
  · let f : ℝ → ℝ := fun s => max (s - 1) 0 * (s - 3)
    have hfc : Continuous f := by fun_prop
    refine ⟨f, hfc, ?_, ?_⟩
    · simp only [f]; norm_num
    · intro lam x hx
      have hfx : f x = 0 := by
        simp only [f]
        rw [max_eq_right (by linarith [hx.2])]
        ring
      have hii : ∀ a b : ℝ, IntervalIntegrable (fun s => (1 : ℝ) * f s) volume a b :=
        fun a b => (by fun_prop : Continuous fun s => (1 : ℝ) * f s).intervalIntegrable a b
      have hs := intervalIntegral.integral_add_adjacent_intervals (hii 0 1) (hii 1 4)
      have h01 : ∫ s in (0 : ℝ)..1, (1 : ℝ) * f s = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro s hs
          rw [uIcc_of_le (by norm_num)] at hs
          simp only [f]
          rw [max_eq_right (by linarith [hs.2])]
          ring
      have h14 : ∫ s in (1 : ℝ)..4, (1 : ℝ) * f s = 0 := by
        rw [intervalIntegral.integral_congr (g := fun s => s ^ 2 - 4 * s + 3)]
        · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s => s ^ 3 / 3 - 2 * s ^ 2 + 3 * s)]
          · norm_num
          · intro s _
            have := ((((hasDerivAt_pow 3 s).div_const 3).sub
              ((hasDerivAt_pow 2 s).const_mul 2)).add ((hasDerivAt_id s).const_mul 3))
            convert this using 1
            · funext y
              simp only [Pi.add_apply, Pi.sub_apply, id]
            · norm_num
              ring
          · exact (by fun_prop : Continuous fun s : ℝ => s ^ 2 - 4 * s + 3).intervalIntegrable _ _
        · intro s hs
          rw [uIcc_of_le (by norm_num)] at hs
          simp only [f]
          rw [max_eq_left (by linarith [hs.1])]
          ring
      rw [← hs, h01, h14, hfx]
      ring
