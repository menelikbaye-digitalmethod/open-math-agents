import OMAStatements.S_oeis_a144642

-- The counterexample and the inert-prime obstruction are due to the preceding proofs by @agchua and @SystemSculpt.
-- Keep the finite divisor list in one place and certify primality separately.
theorem OMA.solution : type_of% @OMA.S_oeis_a144642.main := fun H => by
  obtain ⟨x, y, m, h⟩ := H 3970902 (by decide)
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  have hm : m < 34 := by
    by_contra k
    have := Nat.fib_mono (by omega : 34 ≤ m)
    norm_num at this
    omega
  let ps := [5, 7, 13, 23, 29, 31, 37, 53, 61, 151, 461, 701, 733, 2543, 2879, 30869]
  obtain ⟨p, hp, h8, hd, hn⟩ := (by dsimp only [ps]; decide : ∀ m < 34,
    let N := 8 * (3970902 - Nat.fib m) + 1
    ∃ p ∈ ps,
      (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N) m hm
  have := Fact.mk ((by norm_num [ps] : ∀ p ∈ ps, Nat.Prime p) p hp)
  have e : 2 * (2 * x) ^ 2 + (2 * y + 1) ^ 2 = 8 * (3970902 - Nat.fib m) + 1 := by
    have : 2 * (2*x)^2 + (2*y+1)^2 = 8*x^2 + 4*(y*(y+1)) + 1 := by ring
    omega
  rw [← e] at hd hn
  obtain ⟨c, hc⟩ := hd
  obtain ⟨a, b⟩ := legendreSym.prime_dvd_of_eq_neg_one (p := p) (a := -2)
    ((legendreSym.eq_neg_one_iff p).2 (by
      rw [show ((-2 : ℤ) : ZMod p) = -2 by norm_num,
        ZMod.exists_sq_eq_neg_two_iff (by rintro rfl; omega)]
      omega))
    (x := (2 * y + 1 : ℕ)) (y := (2 * x : ℕ)) ⟨c, by push_cast; zify at hc; linear_combination hc⟩
  exact hn (((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 b) 2).mul_left 2).add
    (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 a) 2))
