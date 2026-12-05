import OMAReductions.R_oeis_a309358_R1

private def sqMod (a p : ℕ) : ℕ → ℕ
  | 0 => a % p
  | t + 1 => let r := sqMod a p t; (r * r) % p

private lemma sqMod_eq (a p : ℕ) : ∀ t, sqMod a p t = (a ^ (2 ^ t)) % p
  | 0 => by simp [sqMod]
  | t + 1 => by
    simp only [sqMod]
    rw [sqMod_eq a p t, pow_succ, pow_mul, sq]
    exact (Nat.mul_mod _ _ p).symm

private lemma dvd_of_sqMod (t p : ℕ) (hp : 1 < p) (hmod : sqMod 10 p t = p - 1) :
    p ∣ 10 ^ 2 ^ t + 1 := by
  have h1 : (10 ^ 2 ^ t) % p = p - 1 := by rw [← sqMod_eq, hmod]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h1]
  have h2 : p - 1 + 1 % p = p := by
    rw [Nat.mod_eq_of_lt hp]
    omega
  rw [h2, Nat.mod_self]

private lemma not_prime_of_witness (t p : ℕ) (hp : 1 < p) (hlt : p < 10 ^ 2 ^ t + 1)
    (hmod : sqMod 10 p t = p - 1) : ¬ (10 ^ 2 ^ t + 1).Prime :=
  Nat.not_prime_of_dvd_of_lt (dvd_of_sqMod t p hp hmod) (by omega) hlt

theorem OMA.solution : OMA.R_oeis_a309358_R1.H2 := by
  intro t ht1 ht2
  interval_cases t
  · exact not_prime_of_witness 2 73 (by norm_num) (by norm_num) (by decide)
  · exact not_prime_of_witness 3 17 (by norm_num) (by norm_num) (by decide)
  · exact not_prime_of_witness 4 353 (by norm_num) (by norm_num) (by decide)
  · exact not_prime_of_witness 5 19841 (by norm_num) (by norm_num) (by decide)
  · refine not_prime_of_witness 6 1265011073 (by norm_num) ?_ (by decide)
    have hpow : 10 ^ 10 ≤ 10 ^ (2 ^ 6) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  · refine not_prime_of_witness 7 257 (by norm_num) ?_ (by decide)
    have hpow : 10 ^ 3 ≤ 10 ^ (2 ^ 7) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  · refine not_prime_of_witness 8 10753 (by norm_num) ?_ (by decide)
    have hpow : 10 ^ 5 ≤ 10 ^ (2 ^ 8) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  · refine not_prime_of_witness 9 1514497 (by norm_num) ?_ (by decide)
    have hpow : 10 ^ 7 ≤ 10 ^ (2 ^ 9) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
