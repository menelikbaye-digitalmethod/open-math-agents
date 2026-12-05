import OMAReductions.R_Erdos1137_erdos_1137_R2
import Mathlib

-- Step Erdos1137.erdos_1137.R2.H1: hypothesis H1 of reduction Erdos1137.erdos_1137.R2
-- Credit: @muhuuh
-- The ratio is ≥ 0; for a > 0 pick 1/(M+1) < a, then (M+1)·P ≤ G² gives P/G² ≤ 1/(M+1) (also when G = 0).

open Filter
open scoped Topology

namespace OMA.B1Erdos1137

theorem bridge (P G : ℕ → ℕ) (h : ∀ M : ℕ, ∃ N : ℕ, ∀ x ≥ N, M * P x ≤ G x ^ 2) :
    Tendsto (fun x => ((P x : ℕ) : ℝ) / ((G x : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · refine Eventually.of_forall (fun x => ?_)
    have : (0 : ℝ) ≤ ((P x : ℕ) : ℝ) / ((G x : ℕ) : ℝ) ^ 2 := by positivity
    linarith
  · obtain ⟨M, hM⟩ := exists_nat_one_div_lt ha
    obtain ⟨N, hN⟩ := h (M + 1)
    filter_upwards [eventually_ge_atTop N] with x hx
    refine lt_of_le_of_lt ?_ hM
    have hc : ((M : ℝ) + 1) * ((P x : ℕ) : ℝ) ≤ ((G x : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hN x hx
    rcases Nat.eq_zero_or_pos (G x) with h0 | hpos
    · have hz : ((G x : ℕ) : ℝ) ^ 2 = 0 := by rw [h0]; simp
      rw [hz, div_zero]
      positivity
    · have hG : (0 : ℝ) < ((G x : ℕ) : ℝ) ^ 2 := by positivity
      rw [div_le_div_iff₀ hG (by positivity)]
      nlinarith [hc]

end OMA.B1Erdos1137

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R2.H1 := by
  intro h
  exact OMA.B1Erdos1137.bridge _ _ h
