import OMAReductions.R_oeis_a400795_R2
import Mathlib

/-!
Step oeis-a400795.R2.H1: hypothesis H1 of reduction oeis-a400795.R2.

Integer bounds to a density-zero limit.  Let `c N = initialCount N`.  The integer core says that for
every `M` there is `N₀` with `M * c N ≤ N` for all `N ≥ N₀`.  Dividing by `N > 0` this reads
`c N / N ≤ 1/M`.  Given `ε > 0`, pick `M` with `1/M < ε` (Archimedean property); then
`0 ≤ c N / N ≤ 1/M < ε` for all large `N`, i.e. `c N / N → 0`.  The infinitude component is carried
over unchanged.  (No sorry, no extra axioms.)
-/

open OMA.R_oeis_a400795_R2 Filter OMA.S_oeis_a400795

namespace OeisA400795DensityZero

/-- A quotient bound from the integer inequality `M * c ≤ N`. -/
theorem ratio_le_of_mul_le {c N M : ℕ} (hM : 0 < M) (hN : 0 < N) (h : M * c ≤ N) :
    (c : ℝ) / (N : ℝ) ≤ 1 / (M : ℝ) := by
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hcast : (M : ℝ) * (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hcm : (c : ℝ) * (M : ℝ) ≤ (N : ℝ) := by linarith [hcast]
  have hNM : (0 : ℝ) < (N : ℝ) * (M : ℝ) := by positivity
  calc (c : ℝ) / (N : ℝ) = ((c : ℝ) * (M : ℝ)) / ((N : ℝ) * (M : ℝ)) := by
        field_simp
    _ ≤ (N : ℝ) / ((N : ℝ) * (M : ℝ)) := div_le_div_of_nonneg_right hcm hNM.le
    _ = 1 / (M : ℝ) := by
        field_simp

end OeisA400795DensityZero

theorem OMA.solution : OMA.R_oeis_a400795_R2.H1 := by
  intro h
  obtain ⟨hinf, hcore⟩ := h
  refine ⟨hinf, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- pick `M ≥ 1` with `1/M < ε`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 0 < M ∧ 1 / (M : ℝ) < ε := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((1 : ℝ) / ε)
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      have : (0 : ℝ) < (1 : ℝ) / ε := by positivity
      linarith
    refine ⟨M, by exact_mod_cast hMpos, ?_⟩
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < (M : ℝ))]
    have : 1 < ε * (M : ℝ) := by
      rw [div_lt_iff₀ hε] at hM
      linarith
    linarith
  obtain ⟨N₀, hN₀⟩ := hcore M
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  have hNge : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < N := hN1
  have hbound : (initialCount N : ℝ) / (N : ℝ) ≤ 1 / (M : ℝ) :=
    OeisA400795DensityZero.ratio_le_of_mul_le hM.1 hNpos (hN₀ N hNge)
  have hnn : (0 : ℝ) ≤ (initialCount N : ℝ) / (N : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith [hbound, hM.2]
