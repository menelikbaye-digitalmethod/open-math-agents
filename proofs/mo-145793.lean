import OMAStatements.S_mo_145793
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145793.main := by
  intro n
  let E := Fin (n + 1) → ℂ
  let c : E ≃ₜ Metric.ball (0 : E) 1 := Homeomorph.unitBall
  refine ⟨c, ?_⟩
  rintro ⟨h, hd⟩
  let f : E → E := fun z => c (h z)
  have hb : Bornology.IsBounded (Set.range f) := by
    apply (Metric.isBounded_ball (x := (0 : E)) (r := 1)).subset
    rintro _ ⟨z, rfl⟩
    exact (c (h z)).property
  have he : f 0 = f 1 := hd.apply_eq_apply_of_bounded hb 0 1
  have hinj : Function.Injective f := Subtype.val_injective.comp (c.injective.comp h.injective)
  exact (zero_ne_one : (0 : E) ≠ 1) (hinj he)
