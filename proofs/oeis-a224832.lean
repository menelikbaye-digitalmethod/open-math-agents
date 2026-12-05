import OMAStatements.S_oeis_a224832

/-!
Counterexample: M = 2^15·3^5·5^2·7^2·11·13·17·19·31·43·257 is 6-perfect (σ M = 6M). The even divisors
of 2M are the 2d with d ∣ M, so recipEven (2M) = σ(M)/(2M) = 3 ≠ 2, and M is not perfect.
Same counterexample as the earlier proof by Stefano.
-/

open OMA.S_oeis_a224832 ArithmeticFunction Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a224832.main := fun hC => by
  obtain ⟨M, hMd⟩ : ∃ M, M = 2^15 * 3^5 * 5^2 * 7^2 * 11 * 13 * 17 * 19 * 31 * 43 * 257 := ⟨_, rfl⟩
  have hM : 0 < M := by omega
  have hs : sigma 1 M = 6 * M := by
    subst hMd; repeat rw [isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
    simp (disch := norm_num) only [sigma_one_apply_prime_pow]
    norm_num [sigma_one_apply, Nat.Prime.sum_divisors, sum_range_succ]
  have e : (2 * M).divisors.filter Even = M.divisors.map ⟨(2 * ·), mul_right_injective₀ two_ne_zero⟩ := by
    ext d; simp only [mem_filter, Nat.mem_divisors, mem_map, even_iff_two_dvd, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨⟨h, _⟩, e, he⟩ => ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left two_pos (he ▸ h), by omega⟩, he.symm⟩,
      fun ⟨w, ⟨h, _⟩, he⟩ => ⟨⟨he ▸ mul_dvd_mul_left 2 h, by omega⟩, w, he.symm⟩⟩
  have h3 : recipEven (2 * M) = 3 := by
    rw [recipEven, e, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [sum_congr rfl fun w hw => show (1 : ℚ) / ((2 * w : ℕ) : ℚ) = ((M / w : ℕ) : ℚ) / (2 * M) by
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hw) (by simp [Nat.ne_of_gt (Nat.pos_of_mem_divisors hw)])]; push_cast; field_simp,
      ← sum_div, ← Nat.cast_sum, Nat.sum_div_divisors M fun x => x, ← sigma_one_apply, hs]
    push_cast; field_simp; ring
  have := hC _ ⟨by omega, even_two_mul M, 3, by simp [h3]⟩ fun ⟨P, _, hP, hk⟩ => by
    obtain rfl : P = M := by omega
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul hM, ← sigma_one_apply, hs] at hP; omega
  norm_num [h3] at this
