import OMAStatements.S_mo_460786
import Mathlib
namespace OMA.S_mo_460786

open PowerSeries

private noncomputable def F : ℕ → PowerSeries ℚ
  | 0 => 1
  | n + 1 => derivative (R := ℚ) (rhs * F n)

private lemma product_coeff (f : PowerSeries ℚ) (q : ℕ) :
    (q.factorial : ℚ) * coeff q (exp ℚ * f) =
      ∑ j ∈ Finset.range (q + 1), (q.choose j : ℚ) * ((j.factorial : ℚ) * coeff j f) := by
  rw [mul_comm (exp ℚ) f, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjq : j ≤ q := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hfac : (q.choose j : ℚ) * (j.factorial : ℚ) * ((q-j).factorial : ℚ) =
      (q.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjq
  have hz : ((q-j).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (q-j)
  rw [coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  field_simp
  rw [← hfac]
  ring

private lemma coeff_F (n q : ℕ) : (q.factorial : ℚ) * coeff q (F n) = (R n q : ℚ) := by
  induction n generalizing q with
  | zero =>
      rcases q with _ | q <;> simp [F, R, coeff_one]
  | succ n ih =>
      rw [F, coeff_derivative, rhs, add_mul, one_mul, mul_assoc, map_add,
        coeff_succ_X_mul]
      push_cast [R]
      have hfact : ((q + 1).factorial : ℚ) = (q+1) * (q.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ q
      rw [← ih (q+1), hfact]
      have hp := product_coeff (F n) q
      simp_rw [ih] at hp
      rw [← hp]
      ring

private lemma const_subst (A f : PowerSeries ℚ) (hA : A.constantCoeff = 0) :
    constantCoeff (f.subst A) = f.constantCoeff := by
  show MvPowerSeries.constantCoeff (f.subst A) = _
  rw [constantCoeff_subst (.of_constantCoeff_zero' hA), finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  intro d hd
  rw [map_pow, show MvPowerSeries.constantCoeff A = 0 from hA, zero_pow hd, smul_zero]

end OMA.S_mo_460786

open PowerSeries OMA.S_mo_460786 in
theorem OMA.solution : type_of% @OMA.S_mo_460786.main := by
  intro A hA hDiff n
  have hSub : HasSubst A := .of_constantCoeff_zero' hA
  have iter : ∀ k : ℕ, ((derivative (R := ℚ) : PowerSeries ℚ → PowerSeries ℚ)^[k+1]) A
      = (rhs * F k).subst A := by
    intro k
    induction k with
    | zero => simpa [F] using hDiff
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, derivative_subst hSub, hDiff, F,
          subst_mul hSub, mul_comm]
  rw [← constantCoeff_iterate_derivative, iter, const_subst A _ hA, map_mul]
  have hRhs : constantCoeff rhs = 1 := by simp [rhs]
  rw [hRhs, one_mul, ← coeff_zero_eq_constantCoeff_apply]
  simpa using (coeff_F n 0).symm
