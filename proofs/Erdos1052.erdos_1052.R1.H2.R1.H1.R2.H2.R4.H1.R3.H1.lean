import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4.H1.R3.H1: hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R4.H1.R3. Credit: @palvimaki.
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 →
--        ((Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1) ∧
--        ((Odd e ∧ p % 4 = 3) → 2 ≤ (1 + p ^ e).factorization 2)
--
-- Idea. An odd prime p has remainder 1 or 3 modulo 4.
-- 1. If p has remainder 1, each power of p has remainder 1. If e is even, p ^ e is a square, and it has
--    remainder 1. Then 1 + p ^ e has remainder 2 modulo 4. So 2 divides it and 4 does not divide it.
--    Its 2-adic valuation is 1.
-- 2. If p has remainder 3 and e is odd, p ^ e has remainder 3. Then 4 divides 1 + p ^ e, and its
--    valuation is at least 2.

namespace OMA.Erdos1052ValTwo

private theorem three_odd (k : ℕ) : (3 : ℕ) ^ (2 * k + 1) % 4 = 3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add, Nat.mul_mod, ih]
      norm_num

private theorem val_eq_one {n : ℕ} (hn : n ≠ 0) (h2 : n % 2 = 0) (h4 : ¬ 4 ∣ n) :
    n.factorization 2 = 1 := by
  have low : 0 < n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hn (Nat.dvd_of_mod_eq_zero h2)
  have high : ¬ 2 ≤ n.factorization 2 := by
    intro h
    have h4' : ((2 : ℕ) ^ 2).factorization ≤ n.factorization := by
      rw [Nat.Prime.factorization_pow Nat.prime_two]
      exact Finsupp.single_le_iff.mpr h
    have hdvd : (2 : ℕ) ^ 2 ∣ n :=
      (Nat.factorization_le_iff_dvd (show (2 : ℕ) ^ 2 ≠ 0 by norm_num) hn).mp h4'
    apply h4
    simpa using hdvd
  omega

private theorem two_le_val {n : ℕ} (hn : n ≠ 0) (h4 : 4 ∣ n) : 2 ≤ n.factorization 2 := by
  have hdvd : (2 : ℕ) ^ 2 ∣ n := by simpa using h4
  have h := (Nat.factorization_le_iff_dvd (show (2 : ℕ) ^ 2 ≠ 0 by norm_num) hn).mpr hdvd
  rw [Nat.Prime.factorization_pow Nat.prime_two] at h
  exact Finsupp.single_le_iff.mp h

end OMA.Erdos1052ValTwo

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R3.H1 := by
  intro p e hp hp2
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  constructor
  · rintro (he | hpmod)
    · have he2 : e % 2 = 0 := Nat.even_iff.mp he
      have hk : e = 2 * (e / 2) := by omega
      have hsq : p ^ 2 % 4 = 1 := by
        rcases hmod4 with h | h
        · rw [Nat.pow_mod, h] <;> norm_num
        · rw [Nat.pow_mod, h] <;> norm_num
      have h1 : p ^ e % 4 = 1 := by
        rw [hk, pow_mul, Nat.pow_mod, hsq, one_pow, Nat.mod_eq_of_lt (by norm_num)]
      exact OMA.Erdos1052ValTwo.val_eq_one (by positivity) (by omega)
        (fun h => by have := Nat.mod_eq_zero_of_dvd h; omega)
    · have h1 : p ^ e % 4 = 1 := by
        rw [Nat.pow_mod, hpmod, one_pow, Nat.mod_eq_of_lt (by norm_num)]
      exact OMA.Erdos1052ValTwo.val_eq_one (by positivity) (by omega)
        (fun h => by have := Nat.mod_eq_zero_of_dvd h; omega)
  · rintro ⟨he, hpmod⟩
    have he2 : e % 2 = 1 := Nat.odd_iff.mp he
    have hk : e = 2 * (e / 2) + 1 := by omega
    have h3 : p ^ e % 4 = 3 := by
      rw [Nat.pow_mod, hpmod, hk]
      exact OMA.Erdos1052ValTwo.three_odd _
    exact OMA.Erdos1052ValTwo.two_le_val (by positivity) (Nat.dvd_of_mod_eq_zero (by omega))
