import OMAStatements.S_mo_473509
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_473509.main := by
  intro X V T _ _ _ _ m r _ hr W L D J hv hK F c s hCW hEH
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have htrace (x : X) : Complex.I * (L (∑ j, F j j)) x = (r : ℂ) * s := by
    simp [map_sum, Finset.sum_apply, Finset.mul_sum, hEH]
  have hc : L c = ((r : ℂ) * s / (2 * (Real.pi : ℂ))) • (1 : X → ℂ) := by
    ext x
    rw [hCW, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
    rw [← htrace x]
    ring
  rw [hK, hc, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hm : ((m-1).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (m-1))
  field_simp
  <;> ring
