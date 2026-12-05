import OMAStatements.S_mo_369165
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_369165.main := by
  rintro ⟨g, hg⟩
  -- test on f₁ = 0, f₂ = 1
  have h1 := hg (fun _ => 0) (fun _ => 1) MemLp.zero (fun x => rfl)
    ((memLp_indicator_iff_restrict measurableSet_Ioc).mp
      (memLp_indicator_const 2 measurableSet_Ioc (1 : ℝ) (Or.inr (by simp))))
  simp only [zero_add, mul_one] at h1
  obtain ⟨hgi, hg1⟩ := h1
  have hone : ∫ x, g x = 1 := by
    rw [hg1]; simp
  -- test on f₁ = indicator of a finite-measure set, f₂ = 0
  have hzero : ∀ s, MeasurableSet s → volume s < ⊤ → ∫ x in s, g x = 0 := by
    intro s hs hfin
    have h2 := hg (s.indicator (fun _ => (1 : ℝ))) (fun _ => 0)
      (memLp_indicator_const 2 hs (1 : ℝ) (Or.inr hfin.ne)) (fun x => rfl) MemLp.zero
    have h3 := h2.2
    simp only [add_zero, integral_zero] at h3
    rw [← integral_indicator hs, ← h3]
    congr 1
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  have hae := hgi.ae_eq_zero_of_forall_setIntegral_eq_zero hzero
  have : ∫ x, g x = 0 := by
    rw [integral_congr_ae hae]; simp
  rw [this] at hone
  exact zero_ne_one hone
