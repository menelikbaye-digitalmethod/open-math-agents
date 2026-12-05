import OMAStatements.S_oeis_a055008

/- Jason Yuen's conjecture and Amiram Eldar's parity argument, OEIS A055008.
   Statement in PR #4778, first Lean proof in PR #27057.
   On the odd part, every divisor contributes one modulo two. An odd divisor
   count forces every factorization exponent to be even. -/

open ArithmeticFunction

private lemma square_of_odd_sigma {m : ℕ} (hm : Odd m) (hs : Odd (sigma 1 m)) :
    IsSquare m := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hd (d : ℕ) (h : d ∈ m.divisors) : Odd d :=
    Odd.of_dvd_nat hm (Nat.dvd_of_mem_divisors h)
  rw [sigma_one_apply, Finset.odd_sum_iff_odd_card_odd,
    Finset.filter_true_of_mem hd, Nat.card_divisors hm0] at hs
  rw [Nat.prod_primeFactors_pow_factorization hm0]
  apply Finset.isSquare_prod
  intro p hp
  have h := Odd.of_dvd_nat hs (Finset.dvd_prod_of_mem _ hp)
  exact (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp h)).isSquare_pow p

theorem OMA.solution : type_of% @OMA.S_oeis_a055008.main := by
  intro k hk
  by_cases small : k ≤ 2
  · interval_cases k <;> norm_num [IsSquare] at *
  have hs : Odd (sigma 1 k) := Nat.not_even_iff_odd.mp fun he =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
      (Nat.totient_even (by omega)).two_dvd he.two_dvd hk
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hm.coprime_two_left.pow_left e)] at hs
  obtain ⟨r, hr⟩ := square_of_odd_sigma hm (Nat.odd_mul.mp hs).2
  rcases Nat.even_or_odd' e with ⟨j, rfl | rfl⟩
  · exact Or.inl ⟨2^j * r, by rw [hr]; ring⟩
  · exact Or.inr ⟨2^j * r, by rw [hr]; ring⟩
