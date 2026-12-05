import OMAStatements.S_oeis_a267921

namespace OMA.S_oeis_a267921
open PowerSeries

lemma rs : ∀ n (x : ℤ), state (n + 1) x = true ↔ x ≠ n
  | 0, x => by
    simp [state, step, initial, (by decide : ∀ l c r, rule l c r = true ↔ l = true ∨ ¬c = true)]
    omega
  | n + 1, x => by
    simp [state.eq_2 (n + 1), step, rs n,
      (by decide : ∀ l c r, rule l c r = true ↔ l = true ∨ ¬c = true)]
    omega

lemma enc (n : ℕ) : ∀ m ≤ 2 * n + 1, encode (state (n + 1)) (-(n + 1 : ℕ)) m + 1 = 2 ^ m
  | 0, _ => rfl
  | m + 1, h => by
    have := enc n m (by omega)
    simp [encode, bit, rs, pow_succ] at this ⊢
    split_ifs <;> omega

lemma value (n : ℕ) : a (n + 1) + 3 = 8 * 4 ^ n := by
  have := enc n _ le_rfl
  rw [pow_succ, pow_mul] at this
  rw [a, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring]
  simp [encode, bit, rs] at *
  split_ifs at * <;> omega

end OMA.S_oeis_a267921

open OMA.S_oeis_a267921 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267921.main := by
  have h (j : ℕ) : (a (j + 1) : ℤ) + 3 = 8 * 4 ^ j := by exact_mod_cast value j
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp
    linear_combination h (k + 2) - 5 * h (k + 1) + 4 * h k
  rw [show ((1 : ℤ⟦X⟧) - X) * (1 - 4 * X) = 1 - C 5 * X ^ 1 + C 4 * X ^ 2 by simp; ring,
    show (1 : ℤ⟦X⟧) + 8 * X ^ 2 = 1 + C 8 * X ^ 2 by simp]
  ext (_ | _ | _ | m) <;> simp only [series, mul_sub, mul_add, mul_one, ← mul_assoc, map_add,
    map_sub, coeff_mul_X_pow', coeff_C, coeff_mk, coeff_mul_C, coeff_one] <;>
    simp [show a 0 = 1 by decide, show a 1 = 5 by decide, show a 2 = 29 by decide] <;>
    linear_combination h (m + 2) - 5 * h (m + 1) + 4 * h m
