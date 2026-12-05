import OMAStatements.S_mo_45747
import Mathlib
open MeasureTheory ProbabilityTheory OMA.S_mo_45747

theorem OMA.solution : type_of% @OMA.S_mo_45747.main := by
  intro Ω E _ _ μ _ P _ α _ h
  let X : Ω → (Index E → ℝ) := fun ω A => ((P ω) A.val).toReal
  have hc (A : Index E) : Measurable (fun ω => X ω A) := (P.measurable_coe A.property).ennreal_toReal
  have hx : Measurable X := measurable_pi_lambda X hc
  refine ⟨X, hx, hc, fun _ _ => rfl, ?_⟩
  intro n B hp
  rw [Measure.map_map (measurable_pi_lambda _ (fun i => measurable_pi_apply (B i))) hx]
  exact h.2 n B hp
