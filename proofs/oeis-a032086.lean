import OMAStatements.S_oeis_a032086

open OMA.S_oeis_a032086 PowerSeries

theorem g k (h : 2 ≤ k) : a k = (3^k - 3^((k+1)/2))/2 := by
  rw [a, if_neg, if_neg] <;> omega

theorem r m : a (m + 5) = 3 * a (m + 4) + 3 * a (m + 3) - 9 * a (m + 2) := by
  obtain ⟨j, rfl | rfl⟩ := m.even_or_odd' <;> simp [g, Nat.add_div, pow_succ, Nat.add_mod] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a032086.main := by
  refine ⟨fun _ h => (Nat.exists_eq_add_of_le' h).elim fun m e => e ▸ r m, ?_, fun n _ ⟨_, _⟩ => ?_, fun n _ _ => by rw [g n (by omega)]; ring⟩
  · ext (_|_|_|_|_|m) <;> simp [sub_mul, mul_sub, mul_assoc, mul_left_comm X, series, coeff_X_pow_mul', r] <;> first | ring1 | norm_num [a]
  rw [g n (by omega), show (n + 1) / 2 = n / 2 by omega]
  ring
