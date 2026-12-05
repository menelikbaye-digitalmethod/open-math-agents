import OMAStatements.S_oeis_a236383
import Mathlib

/-! Witness: with `121 c + 22 n = 10 ^ (2 n + 11) + 1` take `d = 2 n + 10`, `x = 100 c + 20 n`,
`y = x + n ^ 2`, `k = 110 c + 21 n`; then `x (10 ^ (d + 1) + 1) + n ^ 2 = k ^ 2`. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a236383.main := by
  rintro n -
  have ⟨c, hc, hn⟩ : ∃ c, 121 * c + 22 * n = 10 ^ (2 * n + 10) * 10 + 1 ∧ n ^ 2 < c := by
    induction n with
    | zero => exact ⟨826446281, by norm_num⟩
    | succ n ih =>
      obtain ⟨c, hc, hn⟩ := ih
      have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      exact ⟨100 * c + 18 * n - 1, by rw [show 2 * (n + 1) + 10 = 2 * n + 10 + 2 by ring, pow_add]; omega, by omega⟩
  refine ⟨2 * n + 10, 110 * c + 21 * n, 100 * c + 20 * n, _, by omega, by omega,
    by rw [pow_succ 10]; omega, rfl, ?_⟩
  rw [pow_succ 10]
  linear_combination (100 * c + 20 * n) * hc
