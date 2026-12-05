import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1.H2 := by
  classical
  intro B f D hD h
  let N := B.sup f + 1
  have maps : ∀ n ∈ B, f n ∈ range N := fun n hn =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup hn))
  let w (j : ℕ) := ((j : ℝ) + 1) / (2 : ℝ) ^ j
  let t (j : ℕ) := 2 * D / ((j : ℝ) + 1)
  change (∑ n ∈ B, w (f n)) ≤ 2 * D
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ j ∈ range N, (t j - t (j + 1)) := by
      apply sum_le_sum
      intro j _
      calc
        _ = ∑ _n ∈ B.filter (fun n => f n = j), w j := by
          apply sum_congr rfl
          intro n hn
          rw [(mem_filter.mp hn).2]
        _ = ((B.filter fun n => f n = j).card : ℝ) * w j := by simp
        _ ≤ D / ((j : ℝ) + 1) ^ 2 := by
          dsimp [w]
          apply (le_div_iff₀ (by positivity)).2
          rw [mul_div_assoc', div_mul_eq_mul_div]
          apply (div_le_iff₀ (by positivity)).2
          calc
            _ = ((B.filter fun n => f n = j).card : ℝ) * ((j : ℝ) + 1) ^ 3 := by ring
            _ ≤ _ := h j
        _ ≤ t j - t (j + 1) := by
          dsimp [t]
          push_cast
          field_simp
          nlinarith [mul_nonneg hD (Nat.cast_nonneg (α := ℝ) j)]
    _ = t 0 - t N := by
      induction N with
      | zero => simp
      | succ k ih => rw [sum_range_succ, ih]; ring
    _ ≤ 2 * D := by
      have ht : 0 ≤ t N := by dsimp [t]; positivity
      simpa [t] using sub_le_self (t 0) ht
