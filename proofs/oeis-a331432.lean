import OMAStatements.S_oeis_a331432

open OMA.S_oeis_a331432

namespace SerCoefficients

theorem binomial_step (n k : ℕ) :
    (n + 2) * binomProduct (n+1) k + (n+1) * binomProduct n k =
      (2*(n+1)+1) * (n+1).choose k * (n+1+k).choose k := by
  by_cases hk : k ≤ n + 1
  · have h := Nat.choose_mul_succ_eq (n+1+k) k
    rw [show n+1+k+1-k = n+2 by omega] at h
    have g := Nat.choose_mul_succ_eq n k
    unfold binomProduct
    calc
      _ = (n+1).choose k * ((n+1+k+1).choose k * (n+2)) +
          (n.choose k * (n+1)) * (n+1+k).choose k := by
            rw [show n+k+1 = n+1+k by omega]
            ring
      _ = ((n+1+k+1) + (n+1-k)) * (n+1).choose k * (n+1+k).choose k := by
            rw [← h, g]
            ring
      _ = _ := by rw [show (n+1+k+1)+(n+1-k) = 2*(n+1)+1 by omega]
  · simp [binomProduct, Nat.choose_eq_zero_of_lt (show n+1 < k by omega),
      Nat.choose_eq_zero_of_lt (show n < k by omega)]

theorem signed_row (n k : ℕ) : rCoeff n k =
    (-1 : ℚ) ^ (n+k) * (n+1 : ℚ) * (binomProduct n k : ℚ) := by
  induction n with
  | zero => cases k <;> simp [rCoeff, wCoeff, binomProduct]
  | succ n ih =>
    have hr : rCoeff (n+1) k = rCoeff n k - (-1 : ℚ)^(n+1) *
        (2*(n+1 : ℚ)+1) * wCoeff (n+1) k := by
      simp only [rCoeff, Finset.sum_range_succ _ (n+1), Nat.cast_add, Nat.cast_one]
      ring
    have h : ((n : ℚ)+2) * (binomProduct (n+1) k : ℚ) +
        (n+1 : ℚ) * (binomProduct n k : ℚ) =
        (2*(n+1 : ℚ)+1) * ((n+1).choose k : ℚ) * ((n+1+k).choose k : ℚ) := by
      exact_mod_cast binomial_step n k
    rw [hr, ih]
    simp only [wCoeff, pow_add, pow_one, Nat.cast_succ]
    linear_combination ((-1 : ℚ)^n * (-1 : ℚ)^k) * h

theorem bound (n k : ℕ) : triangle n k ≤ binomProduct n k := by
  cases n with
  | zero => cases k <;> simp [triangle, binomProduct]
  | succ n => exact Nat.sub_le _ _

theorem signed_table (n k : ℕ) : tableIV n k =
    (-1 : ℚ) ^ (n+k) * (triangle n k : ℚ) := by
  induction n with
  | zero =>
    cases k <;> simp [tableIV, signed_row, binomProduct, triangle]
  | succ n ih =>
    have hm : triangle n k ≤ binomProduct (n+1) k :=
      (bound n k).trans (Nat.mul_le_mul (Nat.choose_mono k (by omega : n ≤ n+1))
        (Nat.choose_mono k (by omega : n+k+1 ≤ n+1+k+1)))
    rw [show tableIV (n+1) k = tableIV n k + rCoeff (n+1) k / ((n+1 : ℚ)+1) by
      simp only [tableIV, Finset.sum_range_succ _ (n+1), Nat.cast_succ]]
    rw [ih, signed_row, triangle, Nat.cast_sub hm]
    simp only [Nat.cast_succ, pow_add, pow_one]
    field_simp
    <;> ring

end SerCoefficients

theorem OMA.solution : type_of% @OMA.S_oeis_a331432.main := by
  intro h k _
  rw [SerCoefficients.signed_table, abs_mul, abs_pow]
  simp
