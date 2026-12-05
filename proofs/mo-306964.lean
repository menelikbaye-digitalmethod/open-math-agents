import OMAStatements.S_mo_306964
import Mathlib
open Filter Bornology

theorem OMA.solution : type_of% @OMA.S_mo_306964.main := by
  refine ⟨by fun_prop, neg_neg, ?_, ?_, fun _ _ => sq_eq_sq_iff_eq_or_eq_neg⟩
  · intro z
    constructor
    · intro h
      linear_combination -h / 2
    · rintro rfl
      simp
  · have h : IsProperMap (fun z : ℂ => z ^ 2) := by
      apply isProperMap_iff_tendsto_cocompact.mpr
      refine ⟨by fun_prop, ?_⟩
      have hn : Tendsto norm (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simpa [Function.comp_def, norm_pow, Metric.cobounded_eq_cocompact] using (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp hn
    exact h.isClosedMap.isQuotientMap h.continuous (fun w => IsAlgClosed.exists_pow_nat_eq w (by decide))
