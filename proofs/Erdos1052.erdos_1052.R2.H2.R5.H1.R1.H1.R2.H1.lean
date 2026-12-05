import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H1_R2

/-! A Mersenne prime in the unitary divisor sum comes from the odd part unless it is 3.
The binary-period lemma is from the merged R1.H2.R1.H1.R1.H2.R3.H1.R1 reduction
by tsik2011-dev. The product factorization is from Jiho Lee’s merged R2.H2.R3.H1.R4. -/

namespace MersenneCore

private lemma mersenne_not_dvd_two_pow_add_one {p k a : ℕ} (hk : 3 ≤ k) (hp : p + 1 = 2 ^ k) :
    ¬ p ∣ 2 ^ a + 1 := by
  intro hd
  have hk_pos : 0 < k := by omega
  have h8 : 8 ≤ 2 ^ k := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk)
  have hmod_step : 2 ^ k ≡ 1 [MOD p] := by
    rw [← hp]
    change (p + 1) % p = 1 % p
    rw [Nat.add_mod_left]
  let q := a / k
  let r := a % k
  have hr_lt : r < k := Nat.mod_lt a hk_pos
  have hmod_a : 2 ^ a + 1 ≡ 2 ^ r + 1 [MOD p] := by
    have h1 : (2 ^ k) ^ q * 2 ^ r + 1 ≡ 1 ^ q * 2 ^ r + 1 [MOD p] :=
      ((hmod_step.pow q).mul_right (2 ^ r)).add_right 1
    rw [one_pow, one_mul] at h1
    rwa [← Nat.div_add_mod a k, pow_add, pow_mul]
  have hmod_eq : (2 ^ a + 1) % p = (2 ^ r + 1) % p := hmod_a
  have hd_r : p ∣ 2 ^ r + 1 :=
    Nat.dvd_of_mod_eq_zero (hmod_eq.symm.trans (Nat.mod_eq_zero_of_dvd hd))
  have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  have hr_le : 2 ^ r ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 4 ≤ 2 ^ (k - 1) :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hle : p ≤ 2 ^ r + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd_r
  omega

private lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

end MersenneCore

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H1_R2.H1 := by
  classical
  intro a c p ha hc hp herase hd
  rw [MersenneCore.sigma_power_two_times ha hc] at hd
  rcases hp.dvd_mul.mp hd with htwo | hcore
  · left
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (1 + p) with ⟨k, hk⟩ | ⟨r, hr, hrdiv, hodd⟩
    · by_cases hlarge : 3 ≤ k
      · exact False.elim (MersenneCore.mersenne_not_dvd_two_pow_add_one hlarge
          (by simpa only [Nat.add_comm 1 p] using hk) htwo)
      · have hsmall : k ≤ 2 := by omega
        have hp2 := hp.two_le
        interval_cases k <;> norm_num at hk <;> omega
    · have hr2 : r ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
      have hrmem : r ∈ (1 + p).primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrdiv, by omega⟩
      have hmem := Finset.mem_erase.mpr ⟨hr2, hrmem⟩
      rw [herase] at hmem
      exact False.elim (Finset.notMem_empty r hmem)
  · exact Or.inr hcore
