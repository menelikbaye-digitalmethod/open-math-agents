import OMAStatements.S_mo_322136
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_322136.main := by
  intro n hn
  have hmp : MeasurePreserving (fun y : AddCircle (1 : ℝ) => n • y) volume volume :=
    Measure.measurePreserving_zsmul volume hn
  have hm : Measurable (fun x : AddCircle (1 : ℝ) => ((AddCircle.toCircle x : Circle) : ℂ)) :=
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle)).measurable
  have : (fun x : AddCircle (1 : ℝ) => ((AddCircle.toCircle x ^ n : Circle) : ℂ)) =
      (fun x : AddCircle (1 : ℝ) => ((AddCircle.toCircle x : Circle) : ℂ)) ∘ (fun y => n • y) := by
    funext x; simp [AddCircle.toCircle_zsmul]
  rw [this, ← Measure.map_map hm hmp.measurable, hmp.map_eq]
