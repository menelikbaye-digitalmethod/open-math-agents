import OMAStatements.S_oeis_a348889

-- 6 = 2 * 3, 18 = 2 * 3 ^ 2 and 486 = 2 * 3 ^ 5 all have prime factors {2, 3}.
theorem OMA.solution : type_of% @OMA.S_oeis_a348889.main := by
  have h (b : ℕ) (hb : b ≠ 0) : (2 * 3 ^ b).primeFactors = {2, 3} := by
    rw [Nat.primeFactors_mul (by norm_num) (by positivity), Nat.primeFactors_pow _ hb,
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  exact ⟨22, 2, 4, by decide, by decide, by decide, by decide, by decide,
    (h 1 (by decide)).trans (h 5 (by decide)).symm, (h 2 (by decide)).trans (h 5 (by decide)).symm⟩
