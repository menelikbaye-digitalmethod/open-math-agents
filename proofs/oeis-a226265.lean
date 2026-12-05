import OMAStatements.S_oeis_a226265
namespace OMA.S_oeis_a226265

private theorem factor_shift (n i : ℕ) : factor (n + 1) (i + 1) = factor n i := by
  unfold factor
  grind
private theorem one_le_two_pow (n : ℕ) : 1 ≤ (2 : ℚ)^n := by bound
private theorem gaussian_value (n : ℕ) : gaussian n = (2 : ℚ)^(n + 1) - 1 := by
  induction n with
  | zero => norm_num [gaussian]
  | succ n ih =>
      have nonzero : (2 : ℚ)^(n + 1) - 1 ≠ 0 := by
        rw [pow_succ]
        linarith [one_le_two_pow n]
      have shift : (∏ i ∈ Finset.range n, factor (n + 1) (i + 1)) = gaussian n := by
        simp only [factor_shift, gaussian]
      unfold gaussian
      rw [Finset.prod_range_succ', shift, ih]
      simp only [factor, pow_zero]
      field_simp [nonzero] <;> ring

end OMA.S_oeis_a226265

open OMA.S_oeis_a226265

theorem OMA.solution : type_of% @OMA.S_oeis_a226265.main := by
  intro n _
  unfold count
  rw [gaussian_value] <;> ring
