import OMAReductions.R_Erdos663_erdos_663_R2
import Mathlib

-- Step Erdos663.erdos_663.R2.H1: hypothesis H1 of reduction Erdos663.erdos_663.R2
-- Credit: @muhuuh
-- Fix k and diagonalise over j: with thresholds M(j) and G(j) = M(0) + ... + M(j), let J(n) be the
-- largest j ≤ n with G(j) ≤ n and error(n) = 1/(J(n)+1). For n ≥ G 0 the core at j = J(n) gives the
-- bound with (1 + error n); J(n) ≥ j once n ≥ max (G j) j, so error → 0, i.e. error = o(1).

open Filter Asymptotics Topology

theorem OMA.solution : OMA.R_Erdos663_erdos_663_R2.H1 := by
  intro h k hk
  choose M hM using h k hk
  let G : ℕ → ℕ := fun j => ∑ i ∈ Finset.range (j + 1), M i
  have hMG : ∀ j, M j ≤ G j := fun j =>
    Finset.single_le_sum (f := M) (fun i _ => Nat.zero_le _) (Finset.self_mem_range_succ j)
  let J : ℕ → ℕ := fun n => Nat.findGreatest (fun j => G j ≤ n) n
  refine ⟨fun n => 1 / ((J n : ℝ) + 1), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    refine ⟨max (G j) j, fun n hn => ?_⟩
    have hjJ : j ≤ J n := Nat.le_findGreatest (le_of_max_le_right hn) (le_of_max_le_left hn)
    have hJR : (j : ℝ) ≤ (J n : ℝ) := by exact_mod_cast hjJ
    have hpos : (0 : ℝ) < 1 / ((J n : ℝ) + 1) := by positivity
    show dist (1 / ((J n : ℝ) + 1)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    calc 1 / ((J n : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ < ε := hj
  · filter_upwards [eventually_ge_atTop (G 0)] with n hn
    have hspec : G (J n) ≤ n :=
      Nat.findGreatest_spec (P := fun j => G j ≤ n) (Nat.zero_le n) hn
    exact hM (J n) n ((hMG _).trans hspec)
