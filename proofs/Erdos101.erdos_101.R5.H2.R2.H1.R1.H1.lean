import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H1_R1
open EuclideanGeometry MvPolynomial
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1.H1 := by
  intro δ hδ V A f hf hle hA
  set n : ℝ := (V.card : ℝ) with hn
  set c : _ → ℕ := fun p => (A.filter (fun L => f L = p)).card with hc
  have hsum : (A.card : ℝ) = ∑ p ∈ V, (c p : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise hf]
    push_cast
    rfl
  have hsplit := Finset.sum_filter_add_sum_filter_not V (fun p => δ / 2 * n ≤ (c p : ℝ))
    (fun p => (c p : ℝ))
  have h1 : ∑ p ∈ V.filter (fun p => δ / 2 * n ≤ (c p : ℝ)), (c p : ℝ) ≤
      ((V.filter (fun p => δ / 2 * n ≤ (c p : ℝ))).card : ℝ) * n := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    have := hle p (Finset.mem_filter.1 hp).1
    simp only [hn]
    exact_mod_cast this
  have h2 : ∑ p ∈ V.filter (fun p => ¬ δ / 2 * n ≤ (c p : ℝ)), (c p : ℝ) ≤
      ((V.filter (fun p => ¬ δ / 2 * n ≤ (c p : ℝ))).card : ℝ) * (δ / 2 * n) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    exact le_of_lt (not_le.1 (Finset.mem_filter.1 hp).2)
  have h3 : ((V.filter (fun p => ¬ δ / 2 * n ≤ (c p : ℝ))).card : ℝ) ≤ n := by
    simp only [hn]; exact_mod_cast Finset.card_filter_le _ _
  have hn0 : 0 ≤ n := by simp only [hn]; positivity
  have hR0 : (0 : ℝ) ≤ ((V.filter (fun p => δ / 2 * n ≤ (c p : ℝ))).card : ℝ) := by positivity
  set R : ℝ := ((V.filter (fun p => δ / 2 * n ≤ (c p : ℝ))).card : ℝ) with hR
  rcases eq_or_lt_of_le hn0 with h0 | hpos
  · rw [← h0]; simpa using hR0
  · have key : δ * n ^ 2 ≤ R * n + δ / 2 * n ^ 2 := by
      have : (A.card : ℝ) ≤ R * n + n * (δ / 2 * n) := by
        rw [hsum, ← hsplit]
        have := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ δ / 2 * n)
        linarith
      nlinarith
    have : δ / 2 * n * n ≤ R * n := by nlinarith
    exact le_of_mul_le_mul_right this hpos
