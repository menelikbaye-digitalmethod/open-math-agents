import OMAStatements.S_mo_136063
import Mathlib

open OMA.S_mo_136063 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_136063.main := by
  constructor
  · let h : ℝ → ℝ := fun x => if 1 ≤ x then 1 else 0
    refine ⟨fun x => x⁻¹, h, ?_⟩
    rintro ⟨f, hf⟩
    have heq (t : ℝ) (ht : 0 < t) (hlt : t < 1) : f t = t⁻¹ := by
      have hz : (∫ s in 0..t, h (t-s) * f s) = ∫ _s in (0:ℝ)..t, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le ht.le] at hs
        simp [h, if_neg (by linarith [hs.1] : ¬ 1 ≤ t-s)]
      simpa [hz] using (hf t ht).2
    have hi := (hf 2 (by norm_num)).1
    have hr := hi.mono_set (show Set.uIcc (0:ℝ) (1/2) ⊆ Set.uIcc 0 2 by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)
    have hint : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 (1/2) := by
      apply hr.congr
      intro x hx
      rw [Set.uIoc_of_le (by norm_num)] at hx
      simp [h, if_pos (by linarith [hx.2] : 1 ≤ 2-x), heq x hx.1 (by linarith [hx.2])]
    simp at hint
  · refine ⟨fun _ => 0, fun x => 6*x, fun _ => 0, fun x => x, by fun_prop, by fun_prop, by fun_prop, by fun_prop, ?_, ?_, 1, by norm_num, by norm_num⟩
    · intro t ht
      simp
    · intro t ht
      constructor
      · exact (by fun_prop : Continuous (fun s : ℝ => 6*(t-s)*s)).intervalIntegrable ..
      · have he (s : ℝ) : 6*(t-s)*s = (6*t)*s - 6*s^2 := by ring
        simp only [he]
        rw [intervalIntegral.integral_sub ((by fun_prop : Continuous (fun s : ℝ => 6*t*s)).intervalIntegrable ..) ((by fun_prop : Continuous (fun s : ℝ => 6*s^2)).intervalIntegrable ..), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id, integral_pow]
        field_simp
        <;> ring
