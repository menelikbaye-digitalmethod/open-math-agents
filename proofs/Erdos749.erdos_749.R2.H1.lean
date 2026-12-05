import OMAReductions.R_Erdos749_erdos_749_R2

open Filter Asymptotics Set Pointwise AdditiveCombinatorics

theorem OMA.solution : OMA.R_Erdos749_erdos_749_R2.H1 := by
  intro h ε hε
  obtain ⟨A, hdens, C, hC⟩ := h ε hε
  refine ⟨A, hdens, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), Eventually.of_forall fun n => ?_⟩
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_one, mul_one,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (sumRep A n))]
  exact_mod_cast hC n
