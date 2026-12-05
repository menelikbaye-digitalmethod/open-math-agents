import OMAStatements.S_mo_285217

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_285217.main := by
  intro n d hn X y ℓ p lam L _
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · intro β
    rw [← Finset.mul_sum, ← mul_assoc]
    congr 1
    field_simp
  · intro β γ
    have h (δ : Fin d → ℝ) :
        L δ + (n : ℝ) * ∑ j, p |δ j| =
          n * (L δ / n + ∑ j, p |δ j|) := by
      field_simp
    rw [h β, h γ, mul_le_mul_iff_right₀ hnR]
