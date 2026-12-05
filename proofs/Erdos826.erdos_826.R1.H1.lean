import OMAReductions.R_Erdos826_erdos_826_R1
import Mathlib

-- Step Erdos826.erdos_826.R1.H1: hypothesis H1 of reduction Erdos826.erdos_826.R1
-- Credit: @ehsanmok

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos826_erdos_826_R1.H1 := by
  rintro ⟨C, hC, h⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, ?_⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨n, hn, hk⟩ := h (M + 1)
  have hmem : n ∈ {n : ℕ | ∀ k ≥ 1, ((σ 0 (n + k) : ℕ) : ℝ) ≤ (C : ℝ) * k} := by
    intro k hk1
    have hne : n + k ≠ 0 := by omega
    rw [ArithmeticFunction.sigma_zero_apply, Nat.card_divisors hne]
    exact_mod_cast hk k hk1
  have := hM hmem
  omega
