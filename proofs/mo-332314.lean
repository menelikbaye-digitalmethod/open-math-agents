import OMAStatements.S_mo_332314
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332314.main := by
  intro ι _ s g y hy hg
  rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => g i ≤ y)]
  have h2 : 0 ≤ ∑ i ∈ s.filter (fun i => ¬ g i ≤ y), y * (g i)⁻¹ :=
    Finset.sum_nonneg (fun i hi => mul_nonneg hy (inv_nonneg.2 (hg i (Finset.mem_filter.1 hi).1).le))
  refine le_add_of_le_of_nonneg ?_ h2
  push_cast
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨his, hiy⟩ := Finset.mem_filter.1 hi
  have := hg i his
  rw [← div_eq_mul_inv, le_div_iff₀ this]
  linarith
