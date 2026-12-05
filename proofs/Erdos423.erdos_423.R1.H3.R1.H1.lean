import OMAReductions.R_Erdos423_erdos_423_R1_H3_R1
import Mathlib

/-!
# Step `Erdos423.erdos_423.R1.H3.R1.H1`

From `m * a(2^k) ≤ (m + 1) * 2^k` we get `m * (a(2^k) - 2^k) ≤ 2^k`, so the normalised excess
lies in `[0, 1/m]` for all large `k`; taking `m > 1/ε` gives the limit `0`.
-/

open Filter Topology in
theorem OMA.solution : OMA.R_Erdos423_erdos_423_R1_H3_R1.H1 := by
  intro h a ha
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  obtain ⟨K, hK⟩ := h a ha (m0 + 1) (by omega)
  refine ⟨K, fun k hk => ?_⟩
  have hk' := hK k hk
  rw [Real.dist_eq, sub_zero]
  have hN : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hnat : (m0 + 1) * (a (2 ^ k) - 2 ^ k) ≤ 2 ^ k := by
    rcases Nat.le_total (a (2 ^ k)) (2 ^ k) with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle]; simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, Nat.add_sub_cancel_left]
      rw [hd] at hk'
      nlinarith
  have hreal : ((m0 + 1 : ℕ) : ℝ) * ((a (2 ^ k) - 2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast hnat
  have hy : (0 : ℝ) ≤ ((a (2 ^ k) - 2 ^ k : ℕ) : ℝ) := by positivity
  rw [abs_of_nonneg (by positivity)]
  have hm : (0 : ℝ) < ((m0 + 1 : ℕ) : ℝ) := by positivity
  have h1 : ((a (2 ^ k) - 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 1 / ((m0 + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hN hm]
    linarith
  have h2 : 1 / ((m0 + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ hm]
    rw [div_lt_iff₀ hε] at hm0
    push_cast
    nlinarith
  linarith
