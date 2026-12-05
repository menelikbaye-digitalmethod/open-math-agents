import OMAStatements.S_mo_422025
import Mathlib

open MeasureTheory
open scoped NNReal InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_422025.main := by
  intro ε δ hε hεδ Ω _ P _ h
  rcases h with ⟨X, hLp, hcov⟩
  let Y (s : ℝ≥0) : Lp ℝ 2 P := (hLp s).toLp (X s)
  have hY (s t : ℝ≥0) : ⟪Y s, Y t⟫_ℝ =
      Real.log (δ / max ε (min |(t : ℝ) - (s : ℝ)| δ)) := by
    rw [← hcov s t, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hLp s).coeFn_toLp, (hLp t).coeFn_toLp] with ω hs ht
    rw [Real.inner_apply]
    exact congrArg₂ (· * ·) hs ht
  have hδ : 0 < δ := hε.trans hεδ
  have hd (s : ℝ≥0) : ⟪Y s, Y s⟫_ℝ = Real.log (δ / ε) := by
    rw [hY, sub_self, abs_zero, min_eq_left hδ.le, max_eq_left hε.le]
  let g (n : ℕ) : ℝ≥0 := ⟨(n : ℝ) * ε, mul_nonneg (Nat.cast_nonneg n) hε.le⟩
  have hg (n : ℕ) : (g n : ℝ) = (n : ℝ) * ε := rfl
  have hadj (n : ℕ) : Y (g n) = Y (g (n+1)) := by
    have he : ((g (n+1) : ℝ) - (g n : ℝ)) = ε := by
      rw [hg, hg, Nat.cast_add, Nat.cast_one]
      ring
    have hc : ⟪Y (g n), Y (g (n+1))⟫_ℝ = Real.log (δ / ε) := by
      rw [hY, he, abs_of_pos hε, min_eq_left hεδ.le, max_self]
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hd, hd,
      real_inner_comm (Y (g n)) (Y (g (n+1))), hc]
    ring
  have hall (n : ℕ) : Y (g 0) = Y (g n) := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (hadj n)
  obtain ⟨n, hn⟩ := exists_nat_ge (δ / ε)
  have hn' : δ ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn
  have he : ((g n : ℝ) - (g 0 : ℝ)) = (n : ℝ) * ε := by
    rw [hg, hg, Nat.cast_zero, zero_mul, sub_zero]
  have hz : ⟪Y (g 0), Y (g n)⟫_ℝ = 0 := by
    rw [hY, he, abs_of_nonneg (hδ.le.trans hn'), min_eq_right hn',
      max_eq_right hεδ.le, div_self hδ.ne', Real.log_one]
  rw [← hall n, hd] at hz
  exact (Real.log_pos ((lt_div_iff₀ hε).2 (by simpa using hεδ))).ne' hz
