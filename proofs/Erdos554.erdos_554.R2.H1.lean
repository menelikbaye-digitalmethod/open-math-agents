import OMAReductions.R_Erdos554_erdos_554_R2
import Mathlib

open Filter SimpleGraph
open scoped Topology

theorem OMA.solution : OMA.R_Erdos554_erdos_554_R2.H1 := by
  intro hcore n hn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK⟩ := hcore n hn (j + 1)
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hpos, hle⟩ := hK k hk
  set a := SimpleGraph.multicolourGraphRamsey k (cycleGraph (2 * n + 1))
  set b := SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3))
  have hbR : (0 : ℝ) < b := by exact_mod_cast hpos
  have hleR : ((j : ℝ) + 1) * a ≤ b := by exact_mod_cast hle
  have hq0 : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hq0]
  have hq : (a : ℝ) / b ≤ 1 / ((j : ℝ) + 1) := by
    rw [div_le_div_iff₀ hbR (by positivity)]
    linarith
  linarith
