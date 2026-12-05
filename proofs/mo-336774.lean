import OMAStatements.S_mo_336774
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_336774.main := by
  intro E _ _ U hU h0 hc hb
  have hn : U ∈ nhds (0 : E) := hU.mem_nhds h0
  have ha : Absorbent ℝ U := absorbent_nhds_zero hn
  have hb' : Bornology.IsVonNBounded ℝ U := (NormedSpace.isVonNBounded_iff ℝ).mpr hb
  refine ⟨continuous_gauge hc hn, fun x => ⟨gauge_nonneg x, gauge_eq_zero ha hb'⟩,
    fun r x hr => ?_, gauge_add_le hc ha, ?_⟩
  · rw [gauge_smul_of_nonneg hr, smul_eq_mul]
  · exact setOfPred_gauge_lt_one_eq_self_of_isOpen hc h0 hU
