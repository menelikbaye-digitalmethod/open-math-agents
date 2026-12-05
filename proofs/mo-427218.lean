import OMAStatements.S_mo_427218
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427218.main := by
  intro V H _ _ _ _ _ _ i _ _ D hd A hu
  let f (x : D) := (innerSL ℝ (A x)).comp i
  let B := hd.isDenseInducing_val.extend f
  have hc : Continuous B := (uniformContinuous_uniformly_extend ⟨rfl⟩ hd.denseRange_val hu).continuous
  have hb (x : D) : B x = f x := hd.isDenseInducing_val.extend_eq hu.continuous x
  have he (v : V) : Continuous (fun x => B x v) := ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp hc
  refine ⟨B, ⟨?_, he⟩, ?_⟩
  · intro x v
    rw [hb]
    rfl
  · intro B' h
    funext x
    ext v
    apply congrFun (hd.denseRange_val.equalizer (h.2 v) (he v) ?_) x
    funext y
    change B' y v = B y v
    rw [hb, h.1]
    rfl
