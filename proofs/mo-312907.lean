import OMAStatements.S_mo_312907
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_312907.main := by
  intro B
  let k := max B 0 + 2
  have hk : 1 ≤ k := by dsimp [k]; linarith [le_max_right B 0]
  have hk0 : 0 < k := by linarith
  let t : unitInterval := ⟨k⁻¹, inv_nonneg.mpr hk0.le, inv_le_one_of_one_le₀ hk⟩
  let s := Iic t
  have hs : MeasurableSet s := measurableSet_Iic
  let d := s.indicator (fun _ => k)
  have hmean : (∫ x, d x) = 1 := by
    dsimp only [d]
    rw [integral_indicator hs, integral_const]
    simp [Measure.real, s, unitInterval.volume_Iic, t, hk0.ne', inv_nonneg.mpr hk0.le]
  refine ⟨d, measurable_const.indicator hs, ?_, (memLp_const k).indicator hs, hmean, ?_⟩
  · intro x
    exact indicator_nonneg (fun _ _ => hk0.le) _
  · have heq (x : unitInterval) : (d x - 1)^2 = (k - 2) * d x + 1 := by
      by_cases hx : x ∈ s
      · simp [d, hx]; ring
      · simp [d, hx]
    simp_rw [heq]
    have hd : Integrable d := (integrable_const k).indicator hs
    rw [integral_add (hd.const_mul _) (integrable_const _), integral_const_mul, hmean]
    simp
    dsimp [k]
    linarith [le_max_left B 0]
