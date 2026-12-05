import OMAStatements.S_oeis_a329278

/-!
With N = 2^n and t(j) = j(j+1)/2, T(j+1) = (T(j) + j + 1) mod N, so each descent is one wrap past N and
T(j) + N·(descents before j) = t(j). At j = N − 1, T = N/2, which gives N/2 − 1 descents.
Same argument as the earlier proof.
-/

open OMA.S_oeis_a329278 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a329278.main := fun n hn => by
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr; omega
  obtain ⟨M, hN⟩ : ∃ M, 2 ^ n = 2 * M + 2 := ⟨2 ^ (n - 1) - 1, by have := Nat.one_le_two_pow (n := n - 1); omega⟩
  have key : ∀ j < 2 ^ n, T n j + 2 ^ n * ∑ k ∈ range j, (if T n (k + 1) < T n k then 1 else 0) = j * (j + 1) / 2 := by
    intro j; induction j with
    | zero => simp [T]
    | succ j ih =>
      intro hj
      have e : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
        rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + (j + 1) * 2 by ring, Nat.add_mul_div_right _ _ two_pos]
      have hr : T n j < 2 ^ n := Nat.mod_lt _ (by positivity)
      have h1 : T n (j + 1) = (T n j + (j + 1)) % 2 ^ n := by simp only [T, e, Nat.mod_add_mod]
      rw [sum_range_succ, mul_add, e, ← ih (by omega), h1, Nat.add_mod_eq_ite, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hj]
      split_ifs <;> omega
  have hq : (2 * M + 1) * (2 * M + 1 + 1) / 2 = (2 * M + 1) * (M + 1) := by
    rw [show (2 * M + 1) * (2 * M + 1 + 1) = 2 * ((2 * M + 1) * (M + 1)) by ring]; simp
  have hD := key (2 * M + 1) (by omega)
  rw [T, hq, hN, show (2 * M + 1) * (M + 1) = M + 1 + (2 * M + 2) * M by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : M + 1 < 2 * M + 2)] at hD
  rw [descents, card_filter, show 2 ^ n - 1 = 2 * M + 1 by omega]
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * M + 2) (Nat.add_left_cancel hD)
  omega
