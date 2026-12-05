import OMAStatements.S_mo_224090
import Mathlib

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224090.main) := by
  intro h
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hz : ∀ᵐ _t ∂μ, (0 : ℝ) ≤ 0 := .of_forall fun _ ↦ le_rfl
  have test (w : ℝ → ℝ) (hw : MemLp w 2 μ) :
      Integrable (fun t ↦ (0 - |w t|) * (0 - (|w t| + 1))) μ ∧
      0 ≤ ∫ t, (0 - |w t|) * (0 - (|w t| + 1)) ∂μ := by
    have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    refine ⟨?_, integral_nonneg fun t ↦ by simp <;> nlinarith [abs_nonneg (w t)]⟩
    simp_rw [show ∀ t, (0 - |w t|) * (0 - (|w t| + 1)) = w t ^ 2 + |w t| from fun t ↦ by nlinarith [sq_abs (w t)]]
    exact hw.integrable_sq.add (hw.integrable (by norm_num)).norm
  have H : ∀ᵐ _t ∂μ, (0 : ℝ) = 0 + 1 := h 1 (by norm_num) (fun _ ↦ 0) (fun _ ↦ 0) (Equiv.subRight 1) hz hz test
  have := ae_iff.mp H
  simp [μ, Real.volume_Ioo] at this
