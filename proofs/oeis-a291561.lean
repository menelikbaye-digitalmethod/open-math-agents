import OMAStatements.S_oeis_a291561

-- Problem: A291561: Diagonal in triangle A291560: a(n) = -A291560(n+1, n) for n>=1.
-- Credit: @timlantin
-- Only the term j = 2n-1 of the arcsine series contributes to k^(2n-1); with sin = X*S,
-- [x^(j+2)] sin^j = [x^2] S^j = -j/6. Hence a(m+1) = (2m+3)! C(2m,m) / (6*4^m), and the Gamma
-- form satisfies the same first-order recurrence (Gamma(s+1) = s Gamma(s), Gamma(1/2) = sqrt pi).

namespace OMA.P_oeis_a291561

open PowerSeries in
theorem sin_pow_coeff (j : ℕ) : coeff (j + 2) (sin ℚ ^ j) = -(j : ℚ) / 6 := by
  set S : PowerSeries ℚ := mk fun n => coeff (n + 1) (sin ℚ) with hS
  have hsin : sin ℚ = X * S := by
    ext n
    cases n with
    | zero => simp [sin]
    | succ n => rw [coeff_succ_X_mul, hS, coeff_mk]
  have h0 : coeff 0 S = 1 := by simp [hS, sin, coeff_mk]
  have h1 : coeff 1 S = 0 := by simp [hS, sin, coeff_mk]
  have h2 : coeff 2 S = -1 / 6 := by
    simp [hS, sin, coeff_mk, Nat.factorial]
    norm_num
  have key : ∀ j : ℕ, coeff 0 (S ^ j) = 1 ∧ coeff 1 (S ^ j) = 0 ∧
      coeff 2 (S ^ j) = -(j : ℚ) / 6 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨a0, a1, a2⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [pow_succ, coeff_mul]
        simp [a0, h0]
      · rw [pow_succ, coeff_mul]
        simp [Finset.Nat.antidiagonal_succ, a0, a1, h0, h1]
      · rw [pow_succ, coeff_mul]
        simp [Finset.Nat.antidiagonal_succ, a0, a1, a2, h0, h1, h2]
        ring
  rw [hsin, mul_pow, coeff_X_pow_mul']
  simp [(key j).2.2]

theorem coeff_term (m j : ℕ) :
    PowerSeries.coeff m ((PowerSeries.C (Polynomial.X : Polynomial ℚ) *
      PowerSeries.sin (Polynomial ℚ)) ^ j) =
      Polynomial.C (PowerSeries.coeff m (PowerSeries.sin ℚ ^ j)) * Polynomial.X ^ j := by
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
    ← PowerSeries.map_sin (A := ℚ) (Polynomial.C : ℚ →+* Polynomial ℚ), ← map_pow,
    PowerSeries.coeff_map, mul_comm]

theorem a_closed (m : ℕ) : OMA.S_oeis_a291561.a (m + 1) =
    ((2 * m + 3).factorial : ℚ) * (Nat.centralBinom m : ℚ) / (6 * 4 ^ m) := by
  unfold OMA.S_oeis_a291561.a OMA.S_oeis_a291561.T OMA.S_oeis_a291561.asinSin
  have e1 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
  have e2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [e1, e2, map_sum, Polynomial.finsetSum_coeff]
  simp only [PowerSeries.coeff_C_mul, coeff_term, ← mul_assoc, ← map_mul,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  have hmem : 2 * m + 1 ∈ Finset.range (2 * (m + 1 + 1)) := by
    rw [Finset.mem_range]; omega
  have e3 : 2 * m + 3 = (2 * m + 1) + 2 := by omega
  rw [if_pos hmem, e3, sin_pow_coeff]
  have hodd : ¬ Even (2 * m + 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
  have hdiv : (2 * m + 1) / 2 = m := by omega
  unfold OMA.S_oeis_a291561.asinCoeff
  rw [if_neg hodd, hdiv]
  have h4 : (4 : ℚ) ^ m ≠ 0 := by positivity
  have h5 : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

theorem gamma_closed (m : ℕ) :
    (4 : ℝ) ^ (m + 1) * Real.Gamma ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 5 / 2) * (m + 1) =
      3 * Real.pi * (((2 * m + 3).factorial : ℝ) * (Nat.centralBinom m : ℝ) / (6 * 4 ^ m)) := by
  induction m with
  | zero =>
    have h52 : Real.Gamma (5 / 2) = 3 / 4 * Real.Gamma (1 / 2) := by
      have a1 : Real.Gamma (1 / 2 + 1) = 1 / 2 * Real.Gamma (1 / 2) :=
        Real.Gamma_add_one (by norm_num)
      have a2 : Real.Gamma (3 / 2 + 1) = 3 / 2 * Real.Gamma (3 / 2) :=
        Real.Gamma_add_one (by norm_num)
      have e : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
      have e' : (3 / 2 + 1 : ℝ) = 5 / 2 := by norm_num
      rw [e] at a1
      rw [e'] at a2
      rw [a2, a1]; ring
    have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    simp only [Nat.cast_zero, zero_add, Nat.centralBinom_zero, Nat.cast_one]
    rw [h52, Real.Gamma_one_half_eq]
    norm_num [Nat.factorial]
    linear_combination 3 * hpi
  | succ m ih =>
    have g1 : Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) =
        ((m : ℝ) + 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
      have := Real.Gamma_add_one (s := (m : ℝ) + 1 / 2) (by positivity)
      rw [← this]; push_cast; ring_nf
    have g2 : Real.Gamma (((m + 1 : ℕ) : ℝ) + 5 / 2) =
        ((m : ℝ) + 5 / 2) * Real.Gamma ((m : ℝ) + 5 / 2) := by
      have := Real.Gamma_add_one (s := (m : ℝ) + 5 / 2) (by positivity)
      rw [← this]; push_cast; ring_nf
    have hc : ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ) =
        2 * (2 * m + 1) * (Nat.centralBinom m : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hf : ((2 * (m + 1) + 3).factorial : ℝ) =
        (2 * (m : ℝ) + 5) * (2 * m + 4) * ((2 * m + 3).factorial : ℝ) := by
      have e : 2 * (m + 1) + 3 = (2 * m + 3) + 1 + 1 := by ring
      rw [e, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have hcb : (Nat.centralBinom (m + 1) : ℝ) =
        2 * (2 * m + 1) * (Nat.centralBinom m : ℝ) / (m + 1) := by
      rw [eq_div_iff hm]; linear_combination hc
    rw [g1, g2, hf, hcb]
    have step : 3 * Real.pi * ((2 * (m : ℝ) + 5) * (2 * m + 4) * ((2 * m + 3).factorial : ℝ) *
        (2 * (2 * m + 1) * (Nat.centralBinom m : ℝ) / (m + 1)) / (6 * 4 ^ (m + 1))) =
        3 * Real.pi * (((2 * m + 3).factorial : ℝ) * (Nat.centralBinom m : ℝ) / (6 * 4 ^ m)) *
          ((2 * (m : ℝ) + 5) * (m + 2) * (2 * m + 1) / (m + 1)) := by
      rw [pow_succ]
      field_simp
      ring
    rw [step, ← ih]
    push_cast
    field_simp
    ring

end OMA.P_oeis_a291561

theorem OMA.solution : type_of% @OMA.S_oeis_a291561.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [OMA.P_oeis_a291561.a_closed]
  have h := OMA.P_oeis_a291561.gamma_closed m
  have e1 : (-1 / 2 + ((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 / 2 := by push_cast; ring
  have e2 : (3 / 2 + ((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 5 / 2 := by push_cast; ring
  rw [e1, e2]
  have hpi : (3 * Real.pi) ≠ 0 := by positivity
  rw [eq_div_iff hpi]
  push_cast
  linear_combination -h
