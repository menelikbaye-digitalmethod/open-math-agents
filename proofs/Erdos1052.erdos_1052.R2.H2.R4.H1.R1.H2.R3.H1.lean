import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R3
import Mathlib

/-!
Step H1 of reduction Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H2.R3.

Lucas part: for k at least 2, every prime factor of 2^(2^k)+1 is 1 mod 2^(k+2)
(Mathlib, Nat.fermat_primeFactors_one_lt).

3-adic part: T never vanishes on positive integers (lemma T_ne_zero of the reduction
file, used through the import) and T 3 = 3 * T 4 = 12. For an odd
prime r with r = 2 mod 3, 3 divides 1 + r, so 3 divides T 3, which divides T (1 + r),
which divides T r. For p = 1 mod 3 with an even 2-adic valuation of p + 1, the odd part
of p + 1 is 2 mod 3, so it has an odd prime factor r = 2 mod 3, and T r divides T (p + 1).
-/

namespace OMAStepFermatLucasThree

theorem T_three (T : ℕ →* ℕ) (hT2 : T 2 = 2)
    (hTp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) : T 3 = 12 := by
  rw [hTp 3 Nat.prime_three le_rfl]
  have h4 : (1 + 3 : ℕ) = 2 * 2 := by norm_num
  rw [h4, map_mul, hT2]

/-- An odd prime congruent to 2 mod 3 contributes a factor 3. -/
theorem three_dvd_T_of_mod_two (T : ℕ →* ℕ) (hT2 : T 2 = 2)
    (hTp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p))
    (r : ℕ) (hr : r.Prime) (hr3 : 3 ≤ r) (hrm : r % 3 = 2) : 3 ∣ T r := by
  rw [hTp r hr hr3]
  have hdvd : 3 ∣ 1 + r := by omega
  have h1 : T 3 ∣ T (1 + r) := map_dvd T hdvd
  rw [T_three T hT2 hTp] at h1
  exact Dvd.dvd.mul_left (dvd_trans ⟨4, by norm_num⟩ h1) r

/-- An odd number congruent to 2 mod 3 has a prime factor congruent to 2 mod 3. -/
theorem exists_prime_mod_two :
    ∀ m : ℕ, m % 2 = 1 → m % 3 = 2 → ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r % 3 = 2 ∧ 3 ≤ r := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm2 hm3
    have hm1 : m ≠ 1 := by omega
    have hp : (Nat.minFac m).Prime := Nat.minFac_prime hm1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    set r := Nat.minFac m with hrdef
    have hr2 : r ≠ 2 := by
      intro h
      rw [h] at hk
      omega
    have hr3' : r ≠ 3 := by
      intro h
      rw [h] at hk
      omega
    have hr3 : 3 ≤ r := by have := hp.two_le; omega
    by_cases hrm : r % 3 = 2
    · exact ⟨r, hp, ⟨k, hk⟩, hrm, hr3⟩
    · have hr0 : r % 3 ≠ 0 := by
        intro h0
        have h3 : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
        exact hr3' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm
      have hr1 : r % 3 = 1 := by omega
      have hk0 : k ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hk
        omega
      have hklt : k < m := by
        rw [hk]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
      have hk2 : k % 2 = 1 := by
        rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
        · exfalso
          rw [ht] at hk
          have : m = 2 * (r * t) := by rw [hk]; ring
          omega
        · omega
      have hk3 : k % 3 = 2 := by
        have h := hm3
        rw [hk, Nat.mul_mod, hr1] at h
        omega
      obtain ⟨s, hs, hsk, hsm, hs3⟩ := ih k hklt hk2 hk3
      exact ⟨s, hs, dvd_trans hsk ⟨r, by rw [hk]; ring⟩, hsm, hs3⟩

theorem three_part (T : ℕ →* ℕ) (hT2 : T 2 = 2)
    (hTp : ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p)) :
    ∀ p : ℕ, Nat.Prime p → 3 ≤ p →
      (p % 3 = 2 ∨ Even ((p + 1).factorization 2)) → 1 ≤ (T p).factorization 3 := by
  intro p hp hp3 hcase
  have hTne : T p ≠ 0 :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R3.T_ne_zero T hT2 hTp p hp.ne_zero
  suffices h3 : 3 ∣ T p from Nat.Prime.factorization_pos_of_dvd Nat.prime_three hTne h3
  by_cases hpe : p = 3
  · rw [hpe, T_three T hT2 hTp]
    norm_num
  rcases hcase with hmod | heven
  · exact three_dvd_T_of_mod_two T hT2 hTp p hp hp3 hmod
  · have hp0 : p % 3 ≠ 0 := by
      intro h0
      exact hpe ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
    by_cases hmod : p % 3 = 2
    · exact three_dvd_T_of_mod_two T hT2 hTp p hp hp3 hmod
    have hp1 : p % 3 = 1 := by omega
    have hpodd : p % 2 = 1 := by
      rcases Nat.even_or_odd p with ⟨t, ht⟩ | ⟨t, ht⟩
      · exfalso
        have h2 : 2 ∣ p := ⟨t, by omega⟩
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
        omega
      · omega
    set a := (p + 1).factorization 2 with ha
    set m := (p + 1) / 2 ^ a with hmdef
    have hsplit : 2 ^ a * m = p + 1 := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hcop : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two (by omega)
    have hm2 : m % 2 = 1 := by
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · exfalso
        have h2 : 2 ∣ m := ⟨t, by omega⟩
        have := Nat.Coprime.eq_one_of_dvd hcop h2
        omega
      · omega
    obtain ⟨b, hb⟩ := heven
    have hpow : 2 ^ a % 3 = 1 := by
      rw [hb, ← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    have hm3 : m % 3 = 2 := by
      have h : (2 ^ a * m) % 3 = (p + 1) % 3 := by rw [hsplit]
      rw [Nat.mul_mod, hpow] at h
      omega
    obtain ⟨r, hr, hrm, hr3m, hr3⟩ := exists_prime_mod_two m hm2 hm3
    have hTr : 3 ∣ T r := three_dvd_T_of_mod_two T hT2 hTp r hr hr3 hr3m
    have hrp : r ∣ 1 + p := by
      rw [add_comm, ← hsplit]
      exact Dvd.dvd.mul_left hrm _
    rw [hTp p hp hp3]
    exact Dvd.dvd.mul_left (dvd_trans hTr (map_dvd T hrp)) p

theorem lucas_part :
    ∀ k : ℕ, 2 ≤ k → ∀ q ∈ (2 ^ (2 ^ k : ℕ) + 1).primeFactors, 2 ^ (k + 2) ∣ q - 1 := by
  intro k hk q hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ Nat.fermatNumber k := Nat.dvd_of_mem_primeFactors hq
  obtain ⟨j, hj⟩ := Nat.fermat_primeFactors_one_lt k q (by omega) hqp hqd
  exact ⟨j, by rw [hj, Nat.add_sub_cancel, mul_comm]⟩

end OMAStepFermatLucasThree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R3.H1 := by
  intro T hT2 hTp
  exact ⟨OMAStepFermatLucasThree.lucas_part, OMAStepFermatLucasThree.three_part T hT2 hTp⟩
