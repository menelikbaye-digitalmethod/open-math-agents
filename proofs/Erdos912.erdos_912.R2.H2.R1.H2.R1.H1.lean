import OMAReductions.R_Erdos912_erdos_912_R2_H2_R1_H2_R1
import Mathlib

/-!
# Step `Erdos912.erdos_912.R2.H2.R1.H2.R1.H1`

The integer-threshold cross-multiplied Cauchy condition `m |S_a Y_b - S_b Y_a| ≤ Y_a Y_b`
with `Y_n = √(n / log n) > 0` for `n ≥ 2` says `|S_a/Y_a - S_b/Y_b| ≤ 1/m`, so the ratios form
a Cauchy sequence in `ℝ` and converge.
-/

namespace OMAStepErdos912H1

theorem ratio_conv (S D : ℕ → ℝ)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 2 ≤ K ∧ ∀ j k : ℕ, K ≤ j → j ≤ k →
      (m : ℝ) * |S j * D k - S k * D j| ≤ D j * D k)
    (hD : ∀ n : ℕ, 2 ≤ n → 0 < D n) :
    ∃ b : ℝ, Filter.Tendsto (fun N : ℕ => S N / D N) Filter.atTop (nhds b) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  obtain ⟨K, hK2, hK⟩ := h (m0 + 1) (by omega)
  have hm : (0 : ℝ) < ((m0 + 1 : ℕ) : ℝ) := by positivity
  have hinv : 1 / ((m0 + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ hm]
    rw [div_lt_iff₀ hε] at hm0
    push_cast
    nlinarith
  have key : ∀ j k : ℕ, K ≤ j → j ≤ k → |S j / D j - S k / D k| < ε := by
    intro j k hj hjk
    have hDj := hD j (by omega)
    have hDk := hD k (by omega)
    have h1 := hK j k hj hjk
    have h2 : S j / D j - S k / D k = (S j * D k - S k * D j) / (D j * D k) := by
      field_simp
    rw [h2, abs_div, abs_of_pos (mul_pos hDj hDk), div_lt_iff₀ (mul_pos hDj hDk)]
    have h3 : |S j * D k - S k * D j| ≤ 1 / ((m0 + 1 : ℕ) : ℝ) * (D j * D k) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm]
      linarith
    nlinarith [mul_pos hDj hDk]
  refine ⟨K, fun j hj k hk => ?_⟩
  rw [Real.dist_eq]
  rcases le_total j k with hjk | hjk
  · exact key j k hj hjk
  · rw [abs_sub_comm]; exact key k j hk hjk

end OMAStepErdos912H1

theorem OMA.solution : OMA.R_Erdos912_erdos_912_R2_H2_R1_H2_R1.H1 := by
  intro h M hM
  refine OMAStepErdos912H1.ratio_conv _ (fun n : ℕ => Real.sqrt ((n : ℝ) / Real.log n))
    (fun m hm => h M hM m hm) (fun n hn => ?_)
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (Real.log_pos h1))
