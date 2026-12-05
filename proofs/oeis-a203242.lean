import OMAStatements.S_oeis_a203242
import Mathlib.Tactic

open OMA.S_oeis_a203242 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a203242.main := by
  have h : ∀ n, sums n = (2 * 2 ^ n - (n : ℚ) - 2,
      (4 * (2 ^ n) ^ 2 + 2) / 3 - (2 * (n : ℚ) + 2) * 2 ^ n + ((n : ℚ) ^ 2 + 3 * n) / 2) := by
    intro n
    induction n with
    | zero => norm_num [sums]
    | succ n ih => rw [sums, ih]; ext <;> dsimp <;> push_cast <;> ring
  have e : ∀ n, a n = (4 * (2 ^ n) ^ 2 + 2) / 3 - (2 * (n : ℚ) + 2) * 2 ^ n +
      ((n : ℚ) ^ 2 + 3 * n) / 2 := fun n => congrArg Prod.snd (h n)
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    simp [e, pow_add]
    push_cast
    ring
  rw [show (1 - X : ℚ⟦X⟧) ^ 3 * (1 - C 2 * X) ^ 2 * (1 - C 4 * X) = 1 - C 11 * X ^ 1 +
      C 47 * X ^ 2 - C 101 * X ^ 3 + C 116 * X ^ 4 - C 68 * X ^ 5 + C 16 * X ^ 6 by
    simp only [map_ofNat]; ring]
  ext n
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc, coeff_mk,
    coeff_C_mul, coeff_X_pow_mul', coeff_X_pow]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> norm_num [e]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  simp [e, pow_add]
  ring
