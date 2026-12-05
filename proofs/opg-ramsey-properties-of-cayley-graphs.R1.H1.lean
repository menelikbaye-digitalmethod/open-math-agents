import OMAReductions.R_opg_ramsey_properties_of_cayley_graphs_R1
import Mathlib

open OMA.S_opg_ramsey_properties_of_cayley_graphs

theorem OMA.solution : OMA.R_opg_ramsey_properties_of_cayley_graphs_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨2 * (C : ℝ), fun G _ _ hG => ?_⟩
  obtain ⟨S, hsym, hcl, hind⟩ := hC G hG
  set n : ℕ := Fintype.card G with hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set L : ℕ := Nat.log 2 n with hL
  have hpowL : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hLlog : (L : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpowL)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL2 : (L : ℝ) ≤ 2 * Real.log n := by nlinarith
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have conv : ∀ k : ℕ, k ≤ C * L → (k : ℝ) ≤ 2 * (C : ℝ) * Real.log n := by
    intro k hk
    have hk' : (k : ℝ) ≤ (C : ℝ) * L := by exact_mod_cast hk
    have : (C : ℝ) * L ≤ (C : ℝ) * (2 * Real.log n) := mul_le_mul_of_nonneg_left hL2 hC0
    linarith
  exact ⟨S, hsym, fun t ht => conv _ (hcl t ht), fun t ht => conv _ (hind t ht)⟩
