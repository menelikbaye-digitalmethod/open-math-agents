import OMAStatements.S_oeis_a280580
import Mathlib

namespace OMA.S_oeis_a280580

open PowerSeries

noncomputable def Bt : PowerSeries ℚ :=
  PowerSeries.mk fun m => (-1 : ℚ) ^ m / (((m).factorial : ℚ) * ((m + 1).factorial : ℚ))

noncomputable def Ct : PowerSeries ℚ :=
  PowerSeries.mk fun m => 1 / (((m).factorial : ℚ) * ((m + 1).factorial : ℚ))

lemma bessel_eq : besselJ1Div = expand 2 (by norm_num) Bt := by
  ext i
  rw [coeff_expand]
  simp only [besselJ1Div, Bt, coeff_mk]
  by_cases h : Even i
  · rw [if_pos h, if_pos (even_iff_two_dvd.mp h)]
  · rw [if_neg h, if_neg (fun h2 => h (even_iff_two_dvd.mpr h2))]

lemma Bt_const : constantCoeff Bt = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [Bt]

lemma Ct_eq : rescale (-1 : ℚ) Bt = Ct := by
  ext m
  simp only [coeff_rescale, Bt, Ct, coeff_mk]
  rw [← mul_div_assoc, ← pow_add, ← two_mul, pow_mul]; simp

lemma inv_expand : (besselJ1Div)⁻¹ = expand 2 (by norm_num) (Bt⁻¹) := by
  rw [bessel_eq]
  have h1 : (Bt⁻¹ * Bt : PowerSeries ℚ) = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [Bt_const]; norm_num)
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · rw [← map_mul, h1, map_one]
  · rw [constantCoeff_expand, Bt_const]; norm_num


lemma term_eq (n k : ℕ) (hk : k ≤ n) :
    T n k * A238390 k = ((2 * n).factorial : ℚ) * coeff k (Bt⁻¹) *
      (1 / (((n - k).factorial : ℚ) * ((n - k + 1).factorial : ℚ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  have e1 : 2 * (k + m) - 2 * k = 2 * m := by omega
  have e2 : k + m - k = m := by omega
  have hA : A238390 k = ((2 * k).factorial : ℚ) * coeff k (Bt⁻¹) := by
    unfold A238390
    rw [inv_expand]
    have := coeff_expand_mul 2 (by norm_num) (Bt⁻¹) k
    rw [this]
  rw [hA]
  unfold T
  rw [e1, e2]
  push_cast
  rw [Nat.cast_choose ℚ (by omega), Nat.cast_choose ℚ (by omega), e1,
    show 2*m-m=m by omega, Nat.factorial_succ]
  push_cast
  have h1 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((2 * m).factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((m).factorial : ℚ) ≠ 0 := by positivity
  have h4 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have h5 : ((k : ℚ) + m + 1 - k) = m + 1 := by ring
  rw [h5]
  field_simp

end OMA.S_oeis_a280580

open OMA.S_oeis_a280580 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a280580.main := by
  intro n
  have hprod : rescale (-1 : ℚ) (Bt⁻¹) * Ct = 1 := by
    rw [← Ct_eq, ← map_mul, PowerSeries.inv_mul_cancel _ (by rw [Bt_const]; norm_num), map_one]
  have hc := congrArg (coeff n) hprod
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one] at hc
  have : ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * T n k * A238390 k =
      ((2 * n).factorial : ℚ) * ∑ k ∈ Finset.range n.succ,
        (coeff k (rescale (-1 : ℚ) (Bt⁻¹)) * coeff (n - k) Ct) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    rw [mul_assoc, term_eq n k hkn, coeff_rescale]
    simp only [Ct, coeff_mk]
    ring
  rw [this, hc]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]
