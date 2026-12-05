import OMAStatements.S_arxiv_2111_08611
import Mathlib

open scoped BigOperators RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08611.main := by
  intro d n _ v a b
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ‖∑ i, v i‖ ≤ ∑ i, ‖v i‖ := norm_sum_le _ _
    have h2 : ‖∑ i, v i‖ ^ 2 ≤ (∑ i, ‖v i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (∑ i, ‖v i‖) ^ 2 ≤ (Finset.univ : Finset (Fin n)).card * ∑ i, ‖v i‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simp only [Finset.card_univ, Fintype.card_fin] at h3
    linarith
  · have h1 : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by
      have := norm_sub_le (a + b) b
      simpa using this
    have hb := norm_nonneg b
    have ha := norm_nonneg a
    nlinarith [sq_nonneg (‖a + b‖ - ‖b‖), norm_nonneg (a + b)]
  · have := norm_sub_sq_real a b
    linarith
