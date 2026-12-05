import OMAStatements.S_mo_339155
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_339155.main := by
  intro X Y _ _ _ _ _ _ F t hF A hA B hB v hv hk hcl _ hc w hw hleft
  let R := (A t).range
  have hle : R ≤ w.ker := by
    rintro y ⟨x, rfl⟩
    exact hleft x
  let g := R.liftQ w.toLinearMap hle
  have hg : g ≠ 0 := by
    intro h
    apply hw
    ext x
    exact DFunLike.congr_fun h (R.mkQ x)
  have hr : g.range ≠ ⊥ := fun h => hg (LinearMap.range_eq_bot.mp h)
  have hp := mt Submodule.finrank_eq_zero.mp hr
  have hn := g.finrank_range_add_finrank_ker
  have hc' : Module.finrank ℝ (Y ⧸ R) = 1 := hc
  have hz : g.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have he : R = w.ker := le_antisymm hle (by
    intro y hy
    apply (Submodule.Quotient.mk_eq_zero R).mp
    apply LinearMap.ker_eq_bot.mp hz
    simpa only [map_zero] using (show g (Submodule.Quotient.mk y) = 0 from hy))
  refine ⟨he, ?_, ?_, ?_⟩
  · change v ∈ (A t).ker
    rw [hk]
    exact Submodule.subset_span (Set.mem_singleton v)
  · exact (w.comp ((ContinuousLinearMap.apply ℝ Y) v)).hasFDerivAt.comp_hasDerivAt t hB
  · change w (B v) ≠ 0 ↔ B v ∉ R
    rw [he]
    rfl
