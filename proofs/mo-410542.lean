import OMAStatements.S_mo_410542
import Mathlib

open MeasureTheory Filter
open scoped FourierTransform SchwartzMap Pointwise Topology ContDiff

open OMA.S_mo_410542 in
theorem OMA.solution : type_of% @OMA.S_mo_410542.main := by
  intro n c r α C hr hα u _ _ hb
  have hq0 : (0:ℝ) ≤ (2:ℝ) ^ (-α) := by positivity
  have hq1 : (2:ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg : Summable (fun k : ℕ => C * ((2:ℝ) ^ α * ((2:ℝ) ^ (-α)) ^ k)) :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_left _).mul_left _
  have hs : Summable u := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hg
    refine (hb k).trans (le_of_eq ?_)
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    ring_nf
  let L := Lp.toTemperedDistributionCLM ℂ (volume : Measure (Space n)) ⊤
  have h : Tendsto (fun N : ℕ => L (∑ k ∈ Finset.range N, u k)) atTop (𝓝 (L (∑' k, u k))) :=
    (L.continuous.tendsto _).comp hs.hasSum.tendsto_sum_nat
  simp only [map_sum] at h
  exact ⟨_, h⟩
