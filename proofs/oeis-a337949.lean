import OMAStatements.S_oeis_a337949

open OMA.S_oeis_a337949 in

theorem OMA.solution : type_of% @OMA.S_oeis_a337949.main := by
  let f (k : ℕ) : ℕ := if k % 4 < 2 then 1 else 2
  have Q (k : ℕ) : 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega
  have F (k : ℕ) : 2 ^ (k * (k - 1) / 2) % 3 = f k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.triangle_succ, Nat.pow_add, Nat.mul_mod, ih, Q]
      dsimp [f]
      split_ifs <;> omega
  have A (n : ℕ) : a (n + 1) % 3 = (f (n + 1) + f (n + 2)) % 3 := by
    rw [a, if_neg (by omega), show (n + 1) * (n + 1 + 1) / 2 =
      (n + 1 + 1) * (n + 1 + 1 - 1) / 2 by rw [Nat.mul_comm]; rfl, Nat.add_mod, F, F]
  intro n
  refine ⟨?_, ?_, ?_⟩ <;> rw [A] <;> dsimp [f] <;> split_ifs <;> omega
