import OMAStatements.S_mo_428554
import Mathlib

open OMA.S_mo_428554 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_428554.main := by
  intro n
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    rw [ae_iff]; simp
  have h1 : ∫ x in (0 : ℝ)..1, (1 - x ^ n) / (1 - x) = ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range n, x ^ k := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with x hx _
    have : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    rw [div_eq_iff this]
    linear_combination geom_sum_mul x n
  rw [h1, intervalIntegral.integral_finsetSum (fun k _ => (continuous_pow k).intervalIntegrable _ _)]
  simp only [integral_pow, one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, sub_zero]
  rw [Finset.sum_bij (fun k _ => k + 1)]
  · intro a ha; simp only [Finset.mem_range] at ha; simp only [Finset.mem_Icc]; omega
  · intro a _ b _ h; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb; exact ⟨b - 1, by simp; omega, by omega⟩
  · intro a _; push_cast; ring
