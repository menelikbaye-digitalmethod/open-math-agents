import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R1

-- Step Erdos1154.erdos_1154.parts.i.R1.H1: hypothesis H1 of reduction Erdos1154.erdos_1154.parts.i.R1
-- Credit: @ehsanmok

open scoped ENNReal
open Set MeasureTheory

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_i_R1.H1 := by
  unfold OMA.R_Erdos1154_erdos_1154_parts_i_R1.H1
  intro h a ha
  rcases ha with ⟨h0, h1⟩
  rcases eq_or_lt_of_le h0 with h0 | h0
  · subst h0
    refine ⟨⊥, ?_⟩
    apply Set.Countable.dimH_zero
    have hsub : ((⊥ : Subring ℝ) : Set ℝ) ⊆ Set.range ((↑) : ℤ → ℝ) := by
      intro y hy
      rw [SetLike.mem_coe, Subring.mem_bot] at hy
      exact hy
    exact (Set.countable_range _).mono hsub
  rcases eq_or_lt_of_le h1 with h1 | h1
  · subst h1
    refine ⟨⊤, ?_⟩
    rw [Subring.coe_top]
    exact Real.dimH_univ
  · have hne : a ≠ ⊤ := ne_top_of_lt h1
    have hlt : a.toReal < 1 := by
      have := (ENNReal.toReal_lt_toReal hne ENNReal.one_ne_top).mpr h1
      simpa using this
    obtain ⟨R, hR⟩ := h a.toReal (ENNReal.toReal_pos h0.ne' hne) hlt
    exact ⟨R, by rw [hR, ENNReal.ofReal_toReal hne]⟩
