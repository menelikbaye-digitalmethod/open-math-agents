import OMAStatements.S_oeis_a267185

open OMA.S_oeis_a267185
open PowerSeries

theorem K (n : ℕ) : (2 < n → a n = (n + 5*(n%2))/2) ∧ (n < 3 → a n = n%2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _|_|_|_|_|n
  all_goals try decide +kernel
  exact ⟨fun _ => by rw [show a (n+5) = a (n+3) + 1 by rw [a, a, T.eq_1 (n+5), T.eq_1 (n+3), T.eq_1 2]; simp, (ih _ (by omega)).1] <;> omega, by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a267185.main := by
  refine ⟨fun n h => ?_, fun n h e => by simp [(K n).1 h, Nat.even_iff.1 e], fun n h e => by rw [(K n).1 h, Nat.odd_iff.1 e], fun n h => ?_, ?_⟩
  · rw [(K n).1 h, neg_one_pow_eq_pow_mod_two]
    rcases Nat.mod_two_eq_zero_or_one n with e|e <;> simp [e] <;> omega
  · have := K n; have := K (n-1); have := K (n-2); have := K (n-3); omega
  · ext n
    rw [show (X * (1 - X + 3 * X ^ 2 - X ^ 3 - X ^ 4) : ℤ⟦X⟧) = X^1 - X^2 + X^3 + X^3 + X^3 - X^4 - X^5 by ring,
      show (1 - X) ^ 2 * (1 + X) = (1 - X^1 - X^2 + X^3 : ℤ⟦X⟧) by ring]
    simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
    have := K n; have := K (n-1); have := K (n-2); have := K (n-3)
    split_ifs <;> omega
