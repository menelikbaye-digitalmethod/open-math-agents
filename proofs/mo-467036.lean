import OMAStatements.S_mo_467036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467036.main := by
  intro X P Z _ _ _ _ _ _ D G hQ hP hK
  let A := D.toLinearMap.coprod G.toLinearMap
  let B := D.toLinearMap.range.mkQ.comp G.toLinearMap
  let f : A.ker →ₗ[ℝ] B.ker :=
    ((LinearMap.snd ℝ X P).comp A.ker.subtype).codRestrict B.ker (by
      intro w
      change D.toLinearMap.range.mkQ (G w.val.2) = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      have hw : D w.val.1 + G w.val.2 = 0 := w.property
      refine ⟨-w.val.1, ?_⟩
      change D (-w.val.1) = G w.val.2
      rw [map_neg]
      exact neg_eq_of_add_eq_zero_right hw)
  have hf : Function.Surjective f := by
    intro p
    have hp : D.toLinearMap.range.mkQ (G p.val) = 0 := p.property
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hp
    refine ⟨⟨(-x,p.val), ?_⟩, Subtype.ext rfl⟩
    change D (-x) + G p.val = 0
    change D x = G p.val at hx
    simp [hx]
  have : FiniteDimensional ℝ B.ker := Module.Finite.of_surjective f hf
  have : FiniteDimensional ℝ B.range := inferInstance
  have : FiniteDimensional ℝ (P ⧸ B.ker) := Module.Finite.of_surjective B.quotKerEquivRange.symm.toLinearMap B.quotKerEquivRange.symm.surjective
  exact hP (Module.Finite.of_submodule_quotient B.ker)
