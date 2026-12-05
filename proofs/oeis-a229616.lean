import OMAStatements.S_oeis_a229616

open OMA.S_oeis_a229616 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a229616.main := fun n => by
  have := sum_eq_zero (s := n.divisors) fun d _ => show 2 * ((-1 : ℤ) ^ d * d) + weight229616 d * d +
      (if d % 3 = 0 then -2 else 1) * d = 0 by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ d = 6 * q + r := ⟨d / 6, d % 6, by omega, by omega⟩
    interval_cases r <;> simp [weight229616, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod] <;> ring
  simp only [sum_add_distrib, ← mul_sum] at this
  unfold A122858 A229616 A282031
  split_ifs <;> linarith
