import OMAStatements.S_mse_4750578
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mse_4750578.main := by
  intro a f g hg hpos hf hrec N H hH
  induction N with
  | zero => simp
  | succ n ih =>
    obtain ⟨hl, hu⟩ := ih (fun i hi => hH i (by omega))
    have hs : a n ≤ a (n + 1) := by
      simpa [hrec n] using div_nonneg (hf n) (hpos (a n)).le
    have he : (a (n + 1) - a n) * g (a n) = f n := by simp [hrec n, (hpos (a n)).ne']
    have lo := intervalIntegral.integral_mono_on (μ := volume) hs (intervalIntegrable_const (c := g (a n)))
      hg.intervalIntegrable (fun x hx => hg hx.1)
    have up := intervalIntegral.integral_mono_on (μ := volume) hs hg.intervalIntegrable
      (intervalIntegrable_const (c := g (a (n + 1)))) (fun x hx => hg hx.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at lo up
    have := mul_le_mul_of_nonneg_right (hH n (by omega)) (sub_nonneg.mpr (hg hs))
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (b := a n) hg.intervalIntegrable hg.intervalIntegrable]
    constructor <;> nlinarith
