import OMAStatements.S_mo_506545
import Mathlib
open Filter OMA.S_mo_506545
open scoped Topology
private theorem normal_zero (Q : Bases) : Normal Q 0 := by
  intro k hk B h
  have hz : expected Q 0 B = fun _ => 0 := by
    funext n
    have hfalse (j : ℕ) : ¬ ∀ i : Fin k, B i < digit Q 0 (j + i.val + 2) := by
      intro hh
      simpa [digit] using hh ⟨0, hk⟩
    simp [expected, hfalse]
  rw [hz] at h
  have he := (tendsto_atTop.1 h) (1 : ℝ)
  obtain ⟨n, hn⟩ := he.exists
  norm_num at hn
private theorem not_distribution_normal_zero (Q : Bases) : ¬ DistributionNormal Q 0 := by
  intro h
  have hh := h (1/2) 1 (by norm_num) (by norm_num) (by norm_num)
  have hz (n : ℕ) : intervalCount Q 0 (1/2) 1 n = 0 := by
    norm_num [intervalCount, Set.mem_Ico, Int.fract]
  simp only [hz, Nat.cast_zero, zero_div] at hh
  have he := tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) hh
  norm_num at he

theorem OMA.solution : type_of% @OMA.S_mo_506545.main := by
  have hempty : {Q : Bases | {x : ℝ | Normal Q x} = {x : ℝ | DistributionNormal Q x}} = ∅ := by
    ext Q
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hz : (0 : ℝ) ∈ {x : ℝ | Normal Q x} := normal_zero Q
    rw [h] at hz
    exact not_distribution_normal_zero Q hz
  rw [hempty]
  exact MeasurableSet.empty
