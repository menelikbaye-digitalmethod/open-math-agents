import OMAStatements.S_oeis_a217924
open OMA.S_oeis_a217924 PowerSeries Nat
lemma U (r k : ℕ) : a372205 (2 ^ r * (2 * k + 1)) = (-1) ^ (2 ^ r * (2 * k + 1)) * a372205 (2 ^ r * k) + a372205 (2 ^ r * (4 * k + 1) / 2) := by
  obtain ⟨n, h⟩ := exists_eq_add_one.2 (by positivity : 0 < 2 ^ r * (2 * k + 1))
  rw [h, a372205.eq_2, ← h]
  simp [padicValNat.mul, padicValNat.eq_zero_of_not_dvd]
  congr 3 <;> ring_nf <;> omega
lemma P (r k : ℕ) : a372205 (2 ^ r * (2 * k + 1)) = (r - 1) * a372205 (2 ^ r * k) + a372205 (2 ^ (r + 1) * k) := by
  induction r generalizing k with
  | zero => rw [U]; simp [pow_succ]; congr 1; omega
  | succ r ih =>
    rw [U, show 2 ^ (r + 1) * (4 * k + 1) / 2 = 2 ^ r * (2 * (2 * k) + 1) by ring_nf; omega, ih]
    simp [pow_succ', pow_mul]
    ring_nf
lemma L (g : ℕ → ℤ) N : ∑ m ∈ Finset.range (2 * N), g m = ∑ k ∈ Finset.range N, (g (2 * k) + g (2 * k + 1)) := by
  induction N <;> simp_all [Finset.sum_range_succ, mul_add, add_assoc]
def S (n r : ℕ) : ℤ := ∑ m ∈ Finset.range (2 ^ n), a372205 (2 ^ r * m)
theorem OMA.solution : type_of% @OMA.S_oeis_a217924.main := by
  intro A h0 hd n
  rw [show expSeries = exp ℚ by ext; simp [expSeries]] at hd
  have : ∀ n r, (n ! : ℚ) * coeff n (exp ℚ ^ r * A) = S n r := by
    intro n
    induction n with
    | zero => simpa [S, a372205] using h0
    | succ n ih =>
      intro r
      have hc := congr_arg (coeff n) (show d⁄dX ℚ (exp ℚ ^ r * A) = C 2 * (exp ℚ ^ (r + 1) * A) + C (r - 1 : ℚ) * (exp ℚ ^ r * A) by
        rw [Derivation.leibniz, derivative_pow, derivative_exp, hd]
        rcases r with _ | r <;> simp [pow_succ, map_ofNat] <;> ring)
      rw [coeff_derivative, map_add, coeff_C_mul, coeff_C_mul] at hc
      rw [show S (n + 1) r = 2 * S n (r + 1) + (r - 1) * S n r by
        simp [S, pow_succ', L, P, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr! 1
        ring_nf, factorial_succ]
      push_cast [← ih]
      linear_combination ↑n ! * hc
  simpa [S] using this n 0
