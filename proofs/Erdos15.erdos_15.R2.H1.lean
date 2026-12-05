import OMAReductions.R_Erdos15_erdos_15_R2
import Mathlib

-- Step Erdos15.erdos_15.R2.H1: hypothesis H1 of reduction Erdos15.erdos_15.R2
-- Credit: @muhuuh
-- The rational Cauchy bounds j·|s_m - s_n| ≤ 1 make the real partial sums (casts of s) a Cauchy
-- sequence (take 1/(j+1) < ε); ℝ is complete, so they converge.

open Filter Topology

namespace OMA.B1Erdos15

theorem cauchy_bridge (s : ℕ → ℚ)
    (h : ∀ j : ℕ, 0 < j → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (j : ℚ) * |s m - s n| ≤ 1) :
    ∃ l : ℝ, Tendsto (fun N => ((s N : ℚ) : ℝ)) atTop (𝓝 l) := by
  have hc : CauchySeq (fun N => ((s N : ℚ) : ℝ)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h (j + 1) (by omega)
    refine ⟨N, fun n hn => ?_⟩
    have hq := hN n hn N le_rfl
    have hr : ((((j + 1 : ℕ) : ℚ) * |s n - s N| : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr hq
    push_cast at hr
    rw [Real.dist_eq]
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hle : |((s n : ℚ) : ℝ) - ((s N : ℚ) : ℝ)| ≤ 1 / ((j : ℝ) + 1) := by
      rw [le_div_iff₀ hj1]
      linarith
    linarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨l, hl⟩

end OMA.B1Erdos15

theorem OMA.solution : OMA.R_Erdos15_erdos_15_R2.H1 := by
  intro h
  obtain ⟨l, hl⟩ := OMA.B1Erdos15.cauchy_bridge _ h
  refine ⟨l, Tendsto.congr (fun N => ?_) hl⟩
  push_cast
  try rfl
