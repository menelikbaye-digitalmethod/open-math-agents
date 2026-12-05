import OMAReductions.R_Erdos1004_erdos_1004_R1_H2_R1
import Mathlib

-- Step Erdos1004.erdos_1004.R1.H2.R1.H1: hypothesis H1 of the reduction
-- Credit: @shenxicao
-- Apply the hypothesis with d + 1 >= 2. Since k^d <= k^(d+1), a run of length k^(d+1) with pairwise
-- distinct totients contains the run of length k^d; reindexing x = n + i + 1 gives InjOn on the interval.

open Filter

theorem OMA.solution : OMA.R_Erdos1004_erdos_1004_R1_H2_R1.H1 := by
  intro h d hd
  obtain ⟨K0, hK0⟩ := h (d + 1) (by omega)
  rw [eventually_atTop]
  refine ⟨K0, fun k hk => ?_⟩
  obtain ⟨n, hn, hdist⟩ := hK0 k hk
  refine ⟨n, hn, ?_⟩
  have hpow : k ^ d ≤ k ^ (d + 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [Nat.zero_pow (by omega : 0 < d)]
    · exact Nat.pow_le_pow_right hk0 (by omega)
  intro x hx y hy hxy
  simp only [Set.mem_Icc] at hx hy
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · apply hdist (x - n - 1) (y - n - 1) (by omega) (by omega)
    rw [show n + (x - n - 1) + 1 = x by omega, show n + (y - n - 1) + 1 = y by omega]
    exact hxy
  · apply hdist (y - n - 1) (x - n - 1) (by omega) (by omega)
    rw [show n + (x - n - 1) + 1 = x by omega, show n + (y - n - 1) + 1 = y by omega]
    exact hxy.symm
