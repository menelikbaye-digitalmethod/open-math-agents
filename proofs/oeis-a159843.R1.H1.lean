import OMAReductions.R_oeis_a159843_R1
import Mathlib

/-!
# Proof of `oeis-a159843.R1.H1`

Proves that the integer discrepancy bounds `(k + 1) * |2 * C(N) - N| < 2 * N` imply
`C(N) / N → 1 / 2` for sums of two rational cubes (`OEIS A159843`).
-/

theorem OMA.solution : OMA.R_oeis_a159843_R1.H1 := by
  intro hbound
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := hbound k
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNN₀ : N₀ ≤ N := le_of_max_le_left hN
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hInt := hN₀ N hNN₀
  let c : ℕ := OMA.S_oeis_a159843.countSumTwoRatCubes N
  have hReal : ((k : ℝ) + 1) * |2 * (c : ℝ) - (N : ℝ)| < 2 * (N : ℝ) := by
    have hcast :
        (((k : ℤ) + 1 : ℤ) : ℝ) *
          (|2 * ((c : ℕ) : ℤ) - 1 * ((N : ℕ) : ℤ)| : ℝ) <
          ((2 * ((N : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hInt
    simpa [Int.cast_abs, one_mul] using hcast
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdist_eq :
      dist ((c : ℝ) / (N : ℝ)) (1 / 2) = |2 * (c : ℝ) - (N : ℝ)| / (2 * (N : ℝ)) := by
    rw [Real.dist_eq]
    have hsub : (c : ℝ) / (N : ℝ) - 1 / 2 = (2 * (c : ℝ) - (N : ℝ)) / (2 * (N : ℝ)) := by
      field_simp [hN_pos.ne']
    rw [hsub, abs_div, abs_of_pos h2N_pos]
  change dist ((c : ℝ) / (N : ℝ)) (1 / 2) < ε
  rw [hdist_eq]
  have hdiv_lt : |2 * (c : ℝ) - (N : ℝ)| / (2 * (N : ℝ)) < 1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ h2N_pos hk1_pos]
    linarith
  exact hdiv_lt.trans hk
