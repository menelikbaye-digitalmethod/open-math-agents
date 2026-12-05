import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H1_R1

/-! An odd divisor of `11 ^ 512 + 1` supplies a prime congruent to 2 modulo 3. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H3.R1.H1.R1.H2.R1.H1.R1
-- Credit: @asieke
-- H1 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →     64 ≤ padicValNat 2 n →     padicValNat 2 n % 4 = 2 →     padicValNat 2 n % 20 ≠ 10 →     padicValNat 2 n % 28 ≠ 14 →     (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1+11^n.factorization 11 → q%3=1) →     (∀ k ∈ ({7,8,11,14,15,19,23,24,27,28} : Finset ℕ), n.factorization 11 % (2*2^k) ≠ 2^k) →     (∀ d ∈ ({5,7,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →     n.factorization 11 % 1024 = 512 →     ¬ 3 ∣ padicValNat 2 n →     3 ∣ n →     5 ∣ n →     7 ∣ n →     13 ∣ n →     103 ∣ n →     241 ∣ n →     967 ∣ n →     ¬ 31 ∣ n →     ¬ 43 ∣ n →     ¬ 127 ∣ n →     1933 ∣ n →     8191 ∣ n →     padicValNat 2 n ≤ A  -- the case 1024 | v_11(n).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n _ _ _ _ _ _ hres _ _ he
  exfalso
  let e := n.factorization 11
  change e % 1024 = 512 at he
  have hexp : 512 * (2 * (e / 1024) + 1) = e := by omega
  have hpow := (odd_two_mul_add_one (e / 1024)).nat_add_dvd_pow_add_pow (11 ^ 512) 1
  rw [one_pow, ← pow_mul, hexp, add_comm (11 ^ e) 1] at hpow
  let d : ℕ := 1578535964835518545627495431146947018052208210150401
  have hd : d ∣ 11 ^ 512 + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  obtain ⟨q, hq, hqd, hq3⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 d (by decide)
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ 2 ∣ d) hqd
  have hq1 := hres q hq hq2 (hqd.trans (hd.trans hpow))
  exact (by decide : (1 : ℕ) ≠ 2) (hq1.symm.trans hq3)

