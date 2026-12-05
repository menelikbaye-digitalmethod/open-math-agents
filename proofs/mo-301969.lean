import OMAStatements.S_mo_301969
import Mathlib

-- Problem: MathOverflow 301969 (Integration of hypergeometric product for Legendre polynomials)
-- Credit: @scott-cmd11

namespace OMA.P_mo_301969

private lemma ordinaryHypergeometric_eq_sum_of_neg_nat (d : ℕ) (a b c z : ℝ)
    (ha : (d : ℝ) = -a) :
    ordinaryHypergeometric a b c z =
      ∑ i ∈ Finset.range (d + 1), ordinaryHypergeometricCoefficient a b c i * z ^ i := by
  rw [ordinaryHypergeometric, FormalMultilinearSeries.sum]
  rw [tsum_eq_sum (s := Finset.range (d + 1))]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ordinaryHypergeometricSeries_apply_eq]
    rfl
  · intro i hi
    rw [Finset.mem_range, not_lt] at hi
    have hzero : ordinaryHypergeometricSeries ℝ a b c i = 0 :=
      ordinaryHypergeometricSeries_eq_zero_of_neg_nat a b c (Or.inl ha) (by omega)
    simp [hzero]

end OMA.P_mo_301969

theorem OMA.solution : type_of% @OMA.S_mo_301969.main := by
  open OMA.P_mo_301969 in
  intro m n k hmn hmk
  have ha1 : ((n - m : ℕ) : ℝ) = -((m : ℝ) - n) := by
    rw [Nat.cast_sub hmn]
    ring
  have ha2 : ((k - (m + 1) : ℕ) : ℝ) = -((m : ℝ) - k + 1) := by
    rw [Nat.cast_sub hmk]
    push_cast
    ring
  have hfun : ∀ z : ℝ,
      ordinaryHypergeometric ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) z *
        ordinaryHypergeometric ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) z =
      ∑ i ∈ Finset.range (n - m + 1), ∑ j ∈ Finset.range (k - (m + 1) + 1),
        (ordinaryHypergeometricCoefficient ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) i *
          ordinaryHypergeometricCoefficient ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) j) *
          z ^ (i + j) := by
    intro z
    rw [ordinaryHypergeometric_eq_sum_of_neg_nat (n - m) _ _ _ z ha1,
        ordinaryHypergeometric_eq_sum_of_neg_nat (k - (m + 1)) _ _ _ z ha2]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have hpos : (i + j + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      rw [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      ring
    · intro j _
      exact (continuous_const.mul (continuous_pow (i + j))).intervalIntegrable 0 1
  · intro i _
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow (i + j))
