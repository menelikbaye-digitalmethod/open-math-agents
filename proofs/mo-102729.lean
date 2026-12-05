import OMAStatements.S_mo_102729
import Mathlib

open PowerSeries

open OMA.S_mo_102729

theorem OMA.solution : type_of% @OMA.S_mo_102729.main := by
  intro N Z
  have h0 : constantCoeff (pointLog N) = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    simp [pointLog]
  have hs : HasSubst (pointLog N) := by
    change IsNilpotent (constantCoeff (pointLog N))
    rw [h0]
    exact IsNilpotent.zero
  have hconst : coeff 0 (zeta N) = 1 := by
    rw [coeff_zero_eq_constantCoeff]
    change MvPowerSeries.constantCoeff (subst (pointLog N) (exp ℚ)) = 1
    rw [constantCoeff_subst hs]
    simp only [map_pow]
    change (∑ᶠ d : ℕ, coeff d (exp ℚ) • (constantCoeff (pointLog N)) ^ d) = 1
    rw [h0, finsum_eq_single _ 0]
    · simp [coeff_exp]
    · intro d hd
      simp [zero_pow hd]
  have hdiff : derivative ℚ (zeta N) =
      derivative ℚ (pointLog N) * zeta N := by
    rw [zeta, derivative_subst hs, derivative_exp, mul_comm]
  have hrec (n : ℕ) : (n + 1 : ℚ) * coeff (n + 1) (zeta N) =
        ∑ i ∈ Finset.range (n + 1), (N (i + 1) : ℚ) * coeff (n - i) (zeta N) := by
    have h := congrArg (coeff n) hdiff
    rw [coeff_derivative, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (derivative ℚ (pointLog N)) *
          coeff j (zeta N)) n] at h
    rw [mul_comm, h]
    apply Finset.sum_congr rfl
    intro i hi
    rw [coeff_derivative, pointLog, coeff_mk, Nat.cast_add, Nat.cast_one, div_mul_cancel₀]
    positivity
  constructor
  · rintro rfl
    exact ⟨hconst, hrec⟩
  · rintro ⟨hz0, hz⟩
    apply ext
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact hz0.trans hconst.symm
      | succ n =>
        have he : (n + 1 : ℚ) * coeff (n + 1) Z =
            (n + 1 : ℚ) * coeff (n + 1) (zeta N) := by
          rw [hz, hrec]
          apply Finset.sum_congr rfl
          intro i hi
          rw [ih (n - i) (by omega)]
        exact (mul_left_cancel₀ (by positivity : (n + 1 : ℚ) ≠ 0) he)
