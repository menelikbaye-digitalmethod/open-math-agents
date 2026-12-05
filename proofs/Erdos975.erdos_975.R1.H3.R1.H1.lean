import OMAReductions.R_Erdos975_erdos_975_R1_H3_R1
import Mathlib

/-!
# Step `Erdos975.erdos_975.R1.H3.R1.H1`

The integer-threshold cross-multiplied Cauchy condition `m |S_j D_k - S_k D_j| ≤ D_j D_k`
with `D_N = N log N > 0` for `N ≥ 2` says `|S_j/D_j - S_k/D_k| ≤ 1/m`, so the ratios form a
Cauchy sequence in `ℝ` and converge.
-/

namespace OMAStepErdos975H1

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

end OMAStepErdos975H1

theorem OMA.solution : OMA.R_Erdos975_erdos_975_R1_H3_R1.H1 := by
  intro h f hdeg hirr hev
  have hex : ∃ M : ℤ, ∀ n : ℤ, M ≤ n → 1 ≤ f.eval n := Filter.eventually_atTop.mp hev
  refine OMAStepErdos975H1.ratio_conv _ (fun N : ℕ => (N : ℝ) * Real.log N)
    (h f hdeg hirr hex) (fun n hn => ?_)
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos (by linarith) (Real.log_pos h1)
