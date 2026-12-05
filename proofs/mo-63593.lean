import OMAStatements.S_mo_63593
import Mathlib
open OMA.S_mo_63593 MeasureTheory Matrix
open scoped BigOperators
private theorem expandSq {d n : ℕ} (v : Index d n → ℝ) (x : Fin d → ℝ) :
    poly v x ^ 2 = ∑ i, ∑ j, (v i * v j) * (mon i x * mon j x) := by
  simp only [poly, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj; ring

theorem OMA.solution : type_of% @OMA.S_mo_63593.main := by
  classical
  intro d n hd Ω ho X hx hs hm C hc
  have cont (v : Index d n → ℝ) : (∫ x in Ω, poly v x ^ 2) = ∑ i, ∑ j, (v i * v j) * moment Ω i j := by
    simp_rw [expandSq]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl; intro i hi
      rw [integral_finsetSum]
      · simp [moment, integral_const_mul]
      · intro j hj; exact (hm i j).const_mul _
    · intro i hi; apply integrable_finsetSum; intro j hj; exact (hm i j).const_mul _
  have disc (v : Index d n → ℝ) : (∑ x ∈ X, poly v x ^ 2) / X.card = ∑ i, ∑ j, (v i * v j) * sample X i j := by
    simp_rw [expandSq]
    rw [Finset.sum_comm, Finset.sum_div]; apply Finset.sum_congr rfl; intro i hi
    rw [Finset.sum_comm, Finset.sum_div]; apply Finset.sum_congr rfl; intro j hj
    rw [← Finset.mul_sum]; simp only [sample]; ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have herm : (C ^ 2 • moment (n := n) Ω - sample X).IsHermitian := by
    apply Matrix.IsHermitian.ext; intro i j; simp [moment, sample, mul_comm]
  rw [and_iff_right herm]
  apply forall_congr'; intro v
  have q : star v ⬝ᵥ (C ^ 2 • moment Ω - sample X).mulVec v = C ^ 2 * (∫ x in Ω, poly v x ^ 2) - (∑ x ∈ X, poly v x ^ 2) / X.card := by
    rw [cont, disc]; simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro j hj; ring
  rw [q, sub_nonneg]
  have hb : 0 ≤ ∫ x in Ω, poly v x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  nth_rw 1 [← Real.sqrt_sq hc]
  rw [← Real.sqrt_mul (sq_nonneg C), Real.sqrt_le_sqrt_iff (mul_nonneg (sq_nonneg C) hb)]
