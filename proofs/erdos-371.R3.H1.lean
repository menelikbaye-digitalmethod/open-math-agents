import OMAReductions.R_erdos_371_R3
import Mathlib

lemma OMAProof371.aux (c T k : ℕ) (ε : ℝ) (hε : 0 < ε) (hk : 1 / ε < k)
    (key : ((k : ℤ) + 1) * |2 * (c : ℤ) - 1 * (T : ℤ)| < 2 * (T : ℤ)) :
    dist ((c : ℝ) / (T : ℝ)) (1 / 2) < ε := by
  have key' : ((k : ℝ) + 1) * |2 * (c : ℝ) - 1 * (T : ℝ)| < 2 * (T : ℝ) := by
    exact_mod_cast key
  have habs : 0 ≤ |2 * (c : ℝ) - 1 * (T : ℝ)| := abs_nonneg _
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hT : (0 : ℝ) < T := by nlinarith
  have hεk : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hε] at hk
    nlinarith
  rw [Real.dist_eq]
  have heq : (c : ℝ) / T - 1 / 2 = (2 * (c : ℝ) - 1 * (T : ℝ)) / (2 * T) := by
    field_simp
  rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * T), div_lt_iff₀ (by positivity)]
  nlinarith

theorem OMA.solution : OMA.R_erdos_371_R3.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun H hH => OMAProof371.aux _ _ k ε hε hk (hN H hH)⟩
