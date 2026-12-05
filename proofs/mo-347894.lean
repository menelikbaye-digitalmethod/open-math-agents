import OMAStatements.S_mo_347894
import Mathlib

open MeasureTheory OMA.S_mo_347894

theorem OMA.solution : type_of% @OMA.S_mo_347894.main := by
  intro E H _ _ _ _ base p hp hprob W hclosed hconv hinter hnorm κ hsub hsym
  dsimp only
  let μ := base.withDensity p
  have hzero := Lp.coeFn_zero ℝ 2 μ
  have hk : admissible μ = {0} := by
    ext g
    constructor
    · rintro ⟨hn, hb, hi⟩
      have hgi : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
      have he := (integral_eq_zero_iff_of_nonneg_ae hn hgi).mp hi
      exact Set.mem_singleton_iff.mpr (Lp.ext (he.trans hzero.symm))
    · intro hg
      rw [Set.mem_singleton_iff.mp hg]
      refine ⟨?_, ⟨0, ?_⟩, ?_⟩
      · filter_upwards [hzero] with x hx
        rw [hx]
        rfl
      · filter_upwards [hzero] with x hx
        rw [hx]
        simp
      · rw [integral_congr_ae hzero]
        simp
  refine ⟨hk, fun w => ?_⟩
  haveI : IsEmpty {g // g ∈ admissible μ \ {0}} := by
    constructor
    intro g
    exact g.property.2 ((Set.ext_iff.mp hk g.val).mp g.property.1)
  exact iInf_of_empty _
