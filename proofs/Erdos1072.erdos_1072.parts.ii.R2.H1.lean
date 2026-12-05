import OMAReductions.R_Erdos1072_erdos_1072_parts_ii_R2
import Mathlib

-- Step Erdos1072.erdos_1072.parts.ii.R2.H1: hypothesis H1 of reduction Erdos1072.erdos_1072.parts.ii.R2
-- Credit: @muhuuh
-- Keep the same set P. Given ε > 0 choose M > 1/ε; eventually on P we have M · f(p) ≤ p and p > 0, so
-- 0 ≤ f(p)/p ≤ 1/M < ε.

open Filter Topology in
theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_ii_R2.H1 := by
  rintro ⟨P, hP, hd, hM⟩
  refine ⟨P, hP, hd, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hMε⟩ := exists_nat_gt (1 / ε)
  have hMpos : (0 : ℝ) < M := lt_trans (one_div_pos.mpr hε) hMε
  have hpos : ∀ᶠ p in atTop ⊓ 𝓟 P, 0 < p :=
    Filter.Eventually.filter_mono inf_le_left (eventually_gt_atTop 0)
  filter_upwards [hM M, hpos] with p hp hp0
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpR' : (M : ℝ) * (Erdos1072.f p : ℝ) ≤ p := by exact_mod_cast hp
  have hnn : (0 : ℝ) ≤ (Erdos1072.f p : ℝ) / p := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, div_lt_iff₀ hpR]
  have h1 : 1 < ε * M := by
    have := (div_lt_iff₀ hε).mp hMε
    linarith
  rcases Nat.eq_zero_or_pos (Erdos1072.f p) with h0 | h0
  · rw [h0]
    push_cast
    exact mul_pos hε hpR
  · have hf : (0 : ℝ) < (Erdos1072.f p : ℝ) := by exact_mod_cast h0
    calc (Erdos1072.f p : ℝ) < ε * M * (Erdos1072.f p : ℝ) := lt_mul_of_one_lt_left hf h1
      _ = ε * (M * (Erdos1072.f p : ℝ)) := by ring
      _ ≤ ε * p := mul_le_mul_of_nonneg_left hpR' hε.le
