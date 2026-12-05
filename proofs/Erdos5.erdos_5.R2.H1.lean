import OMAReductions.R_Erdos5_erdos_5_R2
import Mathlib

-- Step Erdos5.erdos_5.R2.H1: hypothesis H1 of reduction Erdos5.erdos_5.R2
-- Credit: @muhuuh
-- Build the subsequence recursively: s 0 = F 0 0, s (i+1) = F (i+1) (s i + 1), where F M N ≥ N has
-- |g(F M N) - C| < 1/(M+1). Then s is strictly increasing and |g(s i) - C| < 1/(i+1) → 0.

open Filter Topology

theorem OMA.solution : OMA.R_Erdos5_erdos_5_R2.H1 := by
  intro h C hC
  choose F hFge hF using h C hC
  let s : ℕ → ℕ := fun i => Nat.rec (motive := fun _ => ℕ) (F 0 0) (fun j sj => F (j + 1) (sj + 1)) i
  have hsS : ∀ i, s (i + 1) = F (i + 1) (s i + 1) := fun i => rfl
  have hclose : ∀ i : ℕ, |Erdos5.normalizedGap (s i) - C| < 1 / ((i : ℝ) + 1) := by
    intro i
    cases i with
    | zero => exact hF 0 0
    | succ i => exact hF (i + 1) (s i + 1)
  refine ⟨s, strictMono_nat_of_lt_succ (fun i => ?_), ?_⟩
  · rw [hsS]
    have := hFge (i + 1) (s i + 1)
    omega
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M, fun i hi => ?_⟩
    show dist (Erdos5.normalizedGap (s i)) C < ε
    rw [Real.dist_eq]
    have hiR : (M : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    calc |Erdos5.normalizedGap (s i) - C| < 1 / ((i : ℝ) + 1) := hclose i
      _ ≤ 1 / ((M : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ < ε := hM
