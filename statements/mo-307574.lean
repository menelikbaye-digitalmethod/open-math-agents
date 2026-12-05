import Mathlib

namespace OMA.S_mo_307574

open scoped InnerProductSpace

abbrev Column (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Table (n s : ℕ) := EuclideanSpace ℝ (Fin n × Fin s)
abbrev Term (k p : ℕ) := (j : Fin (p - 1)) × (Fin (j.val + 2) → Fin k)

noncomputable def coord {n k s} (A : Fin s → Column n) (U : Fin k → Column n)
    (j : Fin s) (i : Fin k) : ℝ := ⟪U i, A j⟫_ℝ

noncomputable def residual {n k s} (A : Fin s → Column n) (U : Fin k → Column n) :
    Table n s := WithLp.toLp 2 fun ij =>
  A ij.2 ij.1 - ∑ i, coord A U ij.2 i * U i ij.1

noncomputable def correction {n k s} (p : ℕ) (A : Fin s → Column n) (U : Fin k → Column n) :
    (Fin n → Term k p → ℝ) →ₗ[ℝ] Table n s where
  toFun W := WithLp.toLp 2 fun ij =>
    ∑ t : Term k p, W ij.1 t * ∏ h, coord A U ij.2 (t.2 h)
  map_add' W B := by
    ext ij
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a W := by
    ext ij
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem main : ∀ (n k s p : ℕ) (_ : 2 ≤ p) (A : Fin s → Column n)
    (U : Fin k → Column n), Orthonormal ℝ U →
    (∀ V : Fin k → Column n, Orthonormal ℝ V → ‖residual A U‖ ≤ ‖residual A V‖) →
    ∃ W : Fin n → Term k p → ℝ,
      let R := residual A U
      let T := correction p A U
      (∀ B, ⟪R - T W, T B⟫_ℝ = 0) ∧
      (∀ B, ‖R - T B‖ ^ 2 = ‖R - T W‖ ^ 2 + ‖T W - T B‖ ^ 2) ∧
      (‖R - T W‖ < ‖R‖ ↔ T W ≠ 0) := by
  sorry

end OMA.S_mo_307574
