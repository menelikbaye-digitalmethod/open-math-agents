import OMAStatements.S_mo_482170
import Mathlib

open PowerSeries OMA.S_mo_482170

private noncomputable def T (i : ℕ) : ℚ⟦X⟧ := mk (row i)

private lemma resid : ∀ i : ℕ,
    mk (fun _ => (1 : ℚ)) - ∑ k ∈ Finset.range (i + 1), C (a k) * (X : ℚ⟦X⟧) ^ k * basis k =
      X ^ (i + 1) * basis i * T i
  | 0 => by ext (_ | q) <;> simp [T, row, basis, a, coeff_one, coeff_succ_X_mul]
  | i + 1 => by
    let c : ℚ := (i + 1 : ℕ)
    have hc : (1 - C c * X) * mk (carry (i + 1) (row i)) = T i := by
      ext (_ | q)
      · simp [T, carry]
      · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]; simp only [T, coeff_mk, carry, c]; ring
    have hr : X * T (i + 1) = T i - C (row i 0) + X * (C (2 * c) * mk (carry (i + 1) (row i))) := by
      ext (_ | q)
      · simp [T]
      · rw [map_add, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, coeff_C_mul, coeff_C, if_neg q.succ_ne_zero]
        simp only [T, coeff_mk, row, c]; ring
    have hinv : (1 + C c * X) * (1 + C c * X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
    have hC2 : (C (2 * c) : ℚ⟦X⟧) = 2 * C c := by rw [map_mul, map_ofNat]
    have hst : T i - C (row i 0) * weight (i + 1) = X * weight (i + 1) * T (i + 1) := by
      unfold weight; change T i - C (row i 0) * ((1 - C c * X) * (1 + C c * X)⁻¹) =
        X * ((1 - C c * X) * (1 + C c * X)⁻¹) * T (i + 1)
      linear_combination -(1 + C c * X)⁻¹ * (1 - C c * X) * hr - X * T i * (1 + C c * X)⁻¹ * hC2 -
        X * C (2 * c) * (1 + C c * X)⁻¹ * hc - T i * hinv
    rw [Finset.sum_range_succ, show basis (i + 1) = basis i * weight (i + 1) from Finset.prod_range_succ _ _,
      show a (i + 1) = row i 0 from rfl]
    linear_combination resid i + X ^ (i + 1) * basis i * hst

theorem OMA.solution : type_of% @OMA.S_mo_482170.main := fun n => by
  have h := congrArg (coeff n) (resid n)
  rw [map_sub, coeff_mk, mul_assoc, coeff_X_pow_mul', if_neg (by omega)] at h
  linear_combination -h
