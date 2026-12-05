import OMAStatements.S_oeis_a337951

theorem OMA.solution : type_of% @OMA.S_oeis_a337951.main := by
  have q (x : ℕ) : 4 ^ (x / 2) % 5 = 4 ^ (x % 4 / 2) % 5 := by
    conv_lhs => rw [← Nat.div_add_mod (x / 2) 2, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    simp [show x / 2 % 2 = x % 4 / 2 by omega]
  intro n
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    rw [Nat.ModEq, OMA.S_oeis_a337951.a, if_neg (by omega), Nat.add_mod, q, q (_ * (_ + 1))] <;>
    simp [Nat.mul_mod, Nat.add_mod, h]
