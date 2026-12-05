import OMAReductions.R_GaussCircleProblem_error_isBigO_R1
import Mathlib

-- Step GaussCircleProblem.error_isBigO.R1.H1: hypothesis H1 of reduction GaussCircleProblem.error_isBigO.R1
-- Credit: @muhuuh
-- Diagonalise: with thresholds T(k) and T'(k) = Σ_{i ≤ k} (|T i| + 1) ≥ T(k), let K(r) be the largest
-- k ≤ ⌊r⌋₊ with T'(k) ≤ r and o(r) = 1/(K(r)+1). Then |E r| ≤ r^(1/2 + o r) for r ≥ max (T' 0) 1,
-- and K(r) ≥ k once r ≥ max (T' k) k, so o(r) → 0.

open Filter Topology

theorem OMA.solution : OMA.R_GaussCircleProblem_error_isBigO_R1.H1 := by
  intro h
  choose T hT using h
  classical
  let T' : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), (|T i| + 1)
  have hTT' : ∀ k, T k ≤ T' k := by
    intro k
    have h1 : |T k| + 1 ≤ T' k :=
      Finset.single_le_sum (f := fun i => |T i| + 1) (fun i _ => by positivity)
        (Finset.self_mem_range_succ k)
    linarith [le_abs_self (T k)]
  let K : ℝ → ℕ := fun r => Nat.findGreatest (fun k => T' k ≤ r) ⌊r⌋₊
  refine ⟨fun r => 1 / ((K r : ℝ) + 1), ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨max (T' k) k, fun r hr => ?_⟩
    have hr1 : T' k ≤ r := le_of_max_le_left hr
    have hr2 : (k : ℝ) ≤ r := le_of_max_le_right hr
    have hkK : k ≤ K r := Nat.le_findGreatest (Nat.le_floor hr2) hr1
    have hKR : (k : ℝ) ≤ (K r : ℝ) := by exact_mod_cast hkK
    have hpos : (0 : ℝ) < 1 / ((K r : ℝ) + 1) := by positivity
    show dist (1 / ((K r : ℝ) + 1)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    calc 1 / ((K r : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ < ε := hk
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (max (T' 0) 1)] with r hr
    have hr0 : T' 0 ≤ r := le_of_max_le_left hr
    have hr1 : (1 : ℝ) ≤ r := le_of_max_le_right hr
    have hr0' : (0 : ℝ) ≤ r := by linarith
    have hspec : T' (K r) ≤ r :=
      Nat.findGreatest_spec (P := fun k => T' k ≤ r) (Nat.zero_le _) hr0
    have hE := hT (K r) r ((hTT' (K r)).trans hspec)
    rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr0' _)]
    exact hE
