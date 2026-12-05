import OMAStatements.S_mo_272830
import Mathlib

open scoped ContDiff Manifold

namespace OMA.P_mo_272830

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} {f : X → ℝ}

private theorem smooth_exp (hf : ContMDiff I (𝓘(ℝ, ℝ)) ∞ f) :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞ (Real.exp ∘ f) :=
  Real.contDiff_exp.contMDiff.comp hf

private theorem smooth_log (hf : ContMDiff I (𝓘(ℝ, ℝ)) ∞ f) (hpos : ∀ x, 0 < f x) :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞ (Real.log ∘ f) := by
  intro x
  have hlog : ContDiffAt ℝ ∞ Real.log (f x) := Real.contDiffAt_log.mpr (hpos x).ne'
  exact hlog.contMDiffAt.comp x (hf x)

end OMA.P_mo_272830

open OMA.S_mo_272830 OMA.P_mo_272830

theorem OMA.solution : type_of% @OMA.S_mo_272830.main := by
  intro n M _ _ _ _ _ _
  let e : SmoothFun n M ≃ PositiveFun n M :=
    { toFun := fun f => ⟨Real.exp ∘ f.val, smooth_exp f.property, fun x => Real.exp_pos (f.val x)⟩
      invFun := fun f => ⟨Real.log ∘ f.val, smooth_log f.property.1 f.property.2⟩
      left_inv := fun f => Subtype.ext (funext fun x => Real.log_exp (f.val x))
      right_inv := fun f => Subtype.ext (funext fun x => Real.exp_log (f.property.2 x)) }
  refine ⟨e, fun _ _ => rfl, ?_, ?_⟩
  · intro c hc
    unfold SmoothFamily at hc ⊢
    exact smooth_exp hc
  · intro c hc
    unfold SmoothFamily at hc ⊢
    exact smooth_log hc (fun p => (c p.1).property.2 p.2)
