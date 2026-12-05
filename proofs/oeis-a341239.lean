import OMAStatements.S_oeis_a341239

open OMA.S_oeis_a341239 in
theorem OMA.solution : type_of% @OMA.S_oeis_a341239.main := by
  intro n hn
  unfold a r s
  have h2 : √2 * (√2 * n) = 2 * n := by simp [← mul_assoc]
  have h0 := (Int.floor_le (√2 * n)).lt_of_ne' ((irrational_sqrt_two.mul_natCast (by omega)).ne_int _)
  have h1 := Int.lt_floor_add_one (√2 * n)
  have := Real.one_lt_sqrt_two
  have A : (⌊(1 + √2) * ⌊√2 * n⌋⌋ : ℝ) + 1 ≤ ⌊√2 * n⌋ + 2 * n := by
    exact_mod_cast Int.floor_lt.2 (by push_cast; nlinarith)
  have B : (⌊√2 * n⌋ + 2 * n - 2 : ℝ) ≤ ⌊(1 + √2) * ⌊√2 * n⌋⌋ := by
    exact_mod_cast Int.le_floor.2 (by push_cast; nlinarith [Real.sqrt_two_lt_three_halves])
  constructor <;> linarith
