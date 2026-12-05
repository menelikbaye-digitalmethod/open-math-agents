import OMAStatements.S_mo_351081
import Mathlib

open OMA.S_mo_351081

theorem OMA.solution : type_of% @OMA.S_mo_351081.main := by
  refine ⟨fun n x => 1 - (n : ℝ) * x, fun n => by fun_prop, ?_, ?_⟩
  · exact ⟨fun _ => 1, fun n => by simp⟩
  · intro U hU h0 he
    obtain ⟨g, _, hg⟩ := he
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn' : (0 : ℝ) < n := lt_trans (one_div_pos.mpr hε) hn
    have hm : 1 / (n : ℝ) ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hn')]
      apply (div_lt_iff₀ hn').mpr
      linarith [(div_lt_iff₀ hε).mp hn, mul_comm ε (n : ℝ)]
    have heq := (hg (n : ℤ) _ hm).1
    push_cast at heq
    field_simp [ne_of_gt hn'] at heq
    nlinarith
