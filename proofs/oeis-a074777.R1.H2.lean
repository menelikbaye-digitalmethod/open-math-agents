import OMAReductions.R_oeis_a074777_R1

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a074777_R1.H2 := by
  have q (m p : ℕ) (hp : p.Prime := by norm_num) (h : ¬ p ∣ m := by norm_num) :
      Nat.totient (m * p) = Nat.totient m * (p - 1) := by
    rw [Nat.totient_mul (hp.coprime_iff_not_dvd.2 h).symm, Nat.totient_prime hp]
  have s (k : ℕ) : sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]; simp
  have a := q 2 3
  have b := q 6 5
  have c := q 30 17
  have d := q 510 257
  have e := q 131070 65537
  norm_num at a b c d e
  rintro n (rfl | rfl | rfl | rfl | rfl | rfl)
  · decide
  · rw [a]; decide
  · rw [b, a, show 2 * 4 = 2 ^ 3 from rfl, s]; rfl
  · rw [c, b, a, show 2 * 4 * 16 = 2 ^ 7 from rfl, s]; rfl
  · rw [d, c, b, a, show 2 * 4 * 16 * 256 = 2 ^ 15 from rfl, s]; rfl
  · rw [e, d, c, b, a, show 2 * 4 * 16 * 256 * 65536 = 2 ^ 31 from rfl, s]; rfl
