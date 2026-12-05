import OMAStatements.S_mo_414958
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_414958.main := by
  intro G A _ _ chi1 chi2 eps rho h00 h10 h11
  dsimp
  intro g h
  change rho (g * h) 0 1 * (↑((chi2 (g * h))⁻¹) : A) = rho g 0 1 * (↑((chi2 g)⁻¹) : A) + ((↑(chi1 g) * ↑((chi2 g)⁻¹)) * ↑(eps g)) * (rho h 0 1 * (↑((chi2 h)⁻¹) : A))
  rw [rho.map_mul, Matrix.mul_apply, Fin.sum_univ_two, h00, h11, chi2.map_mul, mul_inv_rev, Units.val_mul]
  have hc : (chi2 h : A) * ↑((chi2 h)⁻¹) = 1 := Units.mul_inv _
  linear_combination (rho g 0 1 * (↑((chi2 g)⁻¹) : A)) * hc
