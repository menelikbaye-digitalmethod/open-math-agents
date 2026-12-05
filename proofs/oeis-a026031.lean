import OMAStatements.S_oeis_a026031
import Mathlib

open OMA.S_oeis_a026031 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a026031.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 4*X := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow, sq (PowerSeries.binomialSeries ℚ _), ← PowerSeries.binomialSeries_add, show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, PowerSeries.binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X, R]
    ring
  simp only [a]
  generalize hd : (_ * _⁻¹ : ℚ⟦X⟧) = G
  have hG := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 hd.symm
  have h1 := congrArg (d⁄dX ℚ) hS
  have h2 := congrArg (d⁄dX ℚ) hG
  simp [← map_ofNat C, Derivation.leibniz] at h1 h2
  simp only [map_ofNat] at h1 h2
  have key : (4*X - 40*X^2 + 136*X^3 - 176*X^4 + 64*X^5)*d⁄dX ℚ G + (40*X - 288*X^2 + 592*X^3 - 288*X^4)*G = 32*X^8 - 64*X^9 := mul_left_cancel₀ (fun h => by simpa [← map_ofNat C] using congrArg (coeff 0) h : (1 - 2*X : ℚ⟦X⟧) ≠ 0) (by
    linear_combination -X*((-2 + 24*X - 108*X^2 + 224*X^3 - 208*X^4 + 64*X^5)*h2 - (20 - 184*X + 584*X^2 - 736*X^3 + 288*X^4)*hG + (-1 + 8*X - 22*X^2 + 24*X^3 - 8*X^4)^2*(S*h1 - 2*d⁄dX ℚ S*hS)))
  have h := congrArg (coeff (m+12)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative, coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h/4
