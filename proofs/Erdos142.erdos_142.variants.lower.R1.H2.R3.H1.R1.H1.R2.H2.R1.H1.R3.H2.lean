import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R3

/-!
Finite initial segment of the conditional bound in SSmurf's reduction of
Erdős problem 142. Divide by the positive weight at N ≥ 2. The sum of the
finitely many earlier ratios bounds each one individually.
-/

open Erdos142 Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R3.H2 := by
  intro k C c ε hC _ _ hevent
  obtain ⟨L, hL⟩ := eventually_atTop.1 hevent
  let weight (n : ℕ) : ℝ := n * exp (-c * log (n : ℝ) ^ ε)
  let ratio (n : ℕ) : ℝ := (r k n : ℝ) / weight n
  let total : ℝ := ∑ n ∈ Finset.range L, ratio n
  have weight_nonneg (n : ℕ) : 0 ≤ weight n := by
    exact mul_nonneg (Nat.cast_nonneg n) (exp_pos _).le
  have ratio_nonneg (n : ℕ) : 0 ≤ ratio n :=
    div_nonneg (Nat.cast_nonneg _) (weight_nonneg n)
  refine ⟨max C total, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro n hn
  rw [mul_assoc]
  change (r k n : ℝ) ≤ max C total * weight n
  by_cases hlarge : L ≤ n
  · have h : (r k n : ℝ) ≤ C * weight n := by
      simpa only [weight, mul_assoc] using hL n hlarge
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_nonneg n))
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hw : 0 < weight n := mul_pos hnpos (exp_pos _)
    have h : ratio n ≤ total :=
      Finset.single_le_sum (fun i _ => ratio_nonneg i) (Finset.mem_range.mpr (by omega))
    exact (div_le_iff₀ hw).mp (h.trans (le_max_right _ _))
