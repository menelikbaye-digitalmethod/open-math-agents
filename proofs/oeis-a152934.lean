import OMAStatements.S_oeis_a152934

open OMA.S_oeis_a152934 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a152934.main := by
  have A : ∀ n, a (n + 2) = 289 * fibR (2*n+1) ^ 2 + 350 * fibR (2*n+1) * fibR (2*n) + 106 * fibR (2*n) ^ 2 := fun n => by
    have := Nat.fib_pos.2 (2*n).succ_pos
    simp [a, RR, SS, lamb, delt, aa, bb, cc, lucR, fibR, Nat.fib_add_two, mul_add]
    generalize h : √_ = s
    have : 0 < s := h ▸ Real.sqrt_pos.2 (by positivity)
    ring_nf
    field_simp
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [A, fibR, Nat.fib_add_two, mul_add]
    ring
  · ext n
    ring_nf
    rcases n with _|_|_|_|_|n <;> simp [← map_ofNat C, coeff_mul_X_pow', A, fibR, Nat.fib_add_two, mul_add] <;> norm_num [a] <;> ring
