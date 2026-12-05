import OMAReductions.R_Erdos854_erdos_854_parts_ii_R1

theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R1.H1 := by
  rintro ⟨D, hD, hev⟩
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨1 / (D : ℝ), by positivity, ?_⟩
  filter_upwards [hev] with k hk
  have hmax : Erdos854.maxGap (Erdos854.kthPrimorial k) ≤
      D * (Erdos854.gapSet (Erdos854.kthPrimorial k)).card :=
    Finset.sup_le fun g hg => hk g hg
  have hmaxR : (Erdos854.maxGap (Erdos854.kthPrimorial k) : ℝ) ≤
      (D : ℝ) * ((Erdos854.gapSet (Erdos854.kthPrimorial k)).card : ℝ) := by
    exact_mod_cast hmax
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDpos]
  linarith
