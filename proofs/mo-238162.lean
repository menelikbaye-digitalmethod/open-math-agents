import OMAStatements.S_mo_238162
import Mathlib
open MeasureTheory Filter OMA.S_mo_238162
open scoped FourierTransform
theorem OMA.solution : type_of% @OMA.S_mo_238162.main := by
  intro P Q hQ R hR f g hg he A hA
  obtain ⟨B,hB⟩ := hR A
  refine ⟨B,hB,?_⟩
  intro b hb
  have hf (u : L2) : ‖(𝓕 u : L2)‖ = ‖u‖ := (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map u
  have hn : ‖g‖ = ‖f‖ := by
    rw [← hf g, ← hf f, Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [hg] with x hx
    rw [hx, norm_mul]
    simp [symbol, apply_ite]
  have hne : ‖g‖ₑ = ‖f‖ₑ := by simp [enorm, nnnorm, hn]
  rw [← hne, Lp.enorm_def]
  let t := {x : ℝ | b ≤ |x|}.indicator (fun x => f x)
  have ha : ENNReal.ofReal A = ‖A‖ₑ := by simp [Real.enorm_eq_ofReal_abs, abs_of_pos hA]
  change ENNReal.ofReal A * eLpNorm t 2 volume ≤ _
  rw [ha, ← eLpNorm_const_smul]
  apply eLpNorm_mono_ae
  filter_upwards [he] with x hx
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hA, hx, norm_mul]
  by_cases h : b ≤ |x|
  · simpa [t, h] using mul_le_mul_of_nonneg_right (hb x h) (norm_nonneg (f x))
  · simp [t, h, mul_nonneg (norm_nonneg _) (norm_nonneg _)]
