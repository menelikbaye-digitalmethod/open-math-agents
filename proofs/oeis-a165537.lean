import OMAStatements.S_oeis_a165537
import Mathlib

open OMA.S_oeis_a165537 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a165537.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 6*X + 5*X^2 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (2 - 36*X + 242*X^2 - 784*X^3 + 1344*X^4 - 1224*X^5 + 536*X^6 - 80*X^7)*(X*d⁄dX ℚ G) + (-8*X + 76*X^2 - 280*X^3 + 544*X^4 - 568*X^5 + 304*X^6 - 80*X^7)*G = -6*X + 40*X^2 - 86*X^3 + 80*X^4 - 28*X^5 := mul_left_cancel₀ (fun h => by simpa [← map_ofNat C] using congrArg (coeff 0) h : (1 - X : ℚ⟦X⟧) ≠ 0) (by
    linear_combination X*((2 - 18*X + 50*X^2 - 54*X^3 + 20*X^4)*h2 - (-12 + 72*X - 120*X^2 + 60*X^3)*hG + (1 - 3*X + 2*X^2)^2*(S*h1 - 2*d⁄dX ℚ S*hS)))
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
    cases i <;> simp [coeff_derivative, mul_comm]
  have h := congrArg (coeff (m+7)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
  linear_combination h/2
