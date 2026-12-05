import OMAStatements.S_oeis_a032088

open OMA.S_oeis_a032088 PowerSeries

theorem g k (h : 2 ≤ k) : a k = (5^k - 5^((k+1)/2))/2 := by
  rw [a, if_neg, if_neg] <;> omega

theorem r m : a (m + 5) = 5 * a (m + 4) + 5 * a (m + 3) - 25 * a (m + 2) := by
  obtain ⟨j, rfl | rfl⟩ := m.even_or_odd' <;> simp [g, Nat.add_div, pow_succ, Nat.add_mod] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a032088.main := by
  refine ⟨fun _ h => (Nat.exists_eq_add_of_le' h).elim fun m e => e ▸ r m, ?_, fun _ _ ⟨k, e⟩ => ?_, fun _ _ ⟨k, e⟩ => ?_⟩
  · ext (_|_|_|_|_|m) <;> simp [sub_mul, mul_sub, mul_assoc, mul_left_comm X, series, coeff_X_pow_mul', r] <;> first | ring1 | norm_num [a]
  all_goals rw [e, g _ (by omega)]; simp [Nat.add_div, ← two_mul]; ring
