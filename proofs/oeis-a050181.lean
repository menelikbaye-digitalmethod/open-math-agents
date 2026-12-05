import OMAStatements.S_oeis_a050181

open OMA.S_oeis_a050181 in
theorem OMA.solution : type_of% @OMA.S_oeis_a050181.main := by
  obtain ⟨h, E, hh⟩ : ∃ h E : ℕ → ℚ, ∀ k, h k = (2 * k + 3).choose k / (2 * k + 3) ∧
    E k = (2 * k + 1).choose k / (6 * k + 3) := ⟨_, _, fun _ => ⟨rfl, rfl⟩⟩
  have hr : ∀ k, h (k + 1) = 2 * (k + 2) * (2 * k + 3) / ((k + 1) * (k + 4)) * h k ∧
      E (k + 1) = 2 * (2 * k + 1) / (k + 2) * E k := fun k => by
    constructor <;> simp (disch := omega) [hh, Nat.cast_choose, Nat.factorial, mul_add,
      (by omega : ∀ k c : ℕ, 2 * k + c - k = k + c)] <;> field
  have A : ∀ m, a m = h m - if m % 3 = 0 then E (m / 3) else 0 := fun m => by
    obtain ⟨j, rfl | rfl | rfl⟩ : ∃ j, m = 3 * j ∨ m = 3 * j + 1 ∨ m = 3 * j + 2 := ⟨m / 3, by omega⟩ <;>
    norm_num [a, T, hh, ArithmeticFunction.moebius_apply_prime, Nat.mul_div_assoc] <;> ring
  intro n hn
  obtain ⟨j, rfl | rfl | rfl⟩ : ∃ j, n = 3 * j + 5 ∨ n = 3 * j + 6 ∨ n = 3 * j + 7 :=
    ⟨(n - 5) / 3, by omega⟩ <;> simp only [A, Nat.reduceSubDiff] <;> norm_num [Nat.mul_add_div, hr] <;> field
