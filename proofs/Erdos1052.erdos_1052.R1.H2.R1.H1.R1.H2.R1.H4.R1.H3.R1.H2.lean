import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1

/-!
Shorter proof of the `z = 11`, `e ≡ 4 (mod 8)` case.

The forced chain `7321, 523, 131, 3` closes the case directly.
If `a` is odd, then `3` divides both `2^a+1` and `131+1`, contradicting `S4`.
If `a` is even, a prime divisor `c = 2 mod 3` of `2^a+1` cannot be `11`, and
`S3` forces it to equal `131`. Both possibilities contradict the odd order of
`4` modulo the respective prime.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1 hiding H1 H2 H3 H4 main

private theorem two_pow_mod_three_even' {m : ℕ} (hm : m % 2 = 0) : (2 ^ m + 1) % 3 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  rw [pow_mul]
  have h4 : ∀ t : ℕ, (2 ^ 2) ^ t % 3 = 1 := fun t => by
    induction t with
    | zero => norm_num
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have := h4 k
  omega

private theorem not_11_dvd_two_pow_even {k : ℕ} : ¬ 11 ∣ 2 ^ (2 * k) + 1 := by
  intro hd
  have h1 : ((2 ^ (2 * k) + 1 : ℕ) : ZMod 11) = 0 := (ZMod.natCast_eq_zero_iff _ 11).mpr hd
  have h4k : (4 : ZMod 11) ^ k = -1 := by
    push_cast at h1
    have hpow : (2 : ZMod 11) ^ (2 * k) = (4 : ZMod 11) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hpow] at h1
    linear_combination h1
  have h4 : (4 : ZMod 11) ^ 5 = 1 := by decide
  have hneg : (-1 : ZMod 11) ^ 5 = 1 := by
    rw [← h4k, ← pow_mul, mul_comm, pow_mul, h4, one_pow]
  have h2z : (2 : ZMod 11) = 0 := by linear_combination -hneg
  have h2d : 11 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 11).mp (by simpa using h2z)
  norm_num at h2d

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  refine ⟨0, fun n hn hrep he _ _ _ _ _ _ _ _ _ => ?_⟩
  exfalso
  have h11 : Nat.Prime 11 := by norm_num
  obtain ⟨h11n, hs⟩ := simple_of_unique_repeated hn.2.ne' hrep
  have h11pf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h11, h11n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h11pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨S1, S2, S3, S4, -, -, S7, -⟩ := facts hP (prime_dvd_prime_pow h11) E
  have hd : 1 + 11 ^ 4 ∣ 1 + 11 ^ n.factorization 11 := one_add_pow_dvd_of_odd_mul he
  have g7321 : 7321 ∈ _ := S7 7321 (by norm_num) (by norm_num) (by decide)
    ((by norm_num : 7321 ∣ 1 + 11 ^ 4).trans hd)
  have g523 : 523 ∈ _ := S1 523 (by norm_num) (by norm_num) (by decide)
    7321 g7321 (by norm_num)
  have g131 : 131 ∈ _ := S1 131 (by norm_num) (by norm_num) (by decide)
    523 g523 (by norm_num)
  have hm0 : padicValNat 2 n ≠ 0 := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)).ne'
  by_cases hm : padicValNat 2 n % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, padicValNat 2 n = 2 * k := ⟨padicValNat 2 n / 2, by omega⟩
    rw [hk] at hm0
    obtain ⟨c, hcp, hcd, hc3⟩ := exists_prime_mod3 (2 ^ (2 * k) + 1)
      (two_pow_mod_three_even' (by omega))
    have hc2 : c ≠ 2 := by
      rintro rfl
      have h2m : 2 ∣ 2 ^ (2 * k) := dvd_pow_self 2 (by omega)
      have : 2 ∣ 1 := (Nat.dvd_add_right h2m).mp hcd
      omega
    have hc11 : c ≠ 11 := fun h => not_11_dvd_two_pow_even (h ▸ hcd)
    have hcP : c ∈ _ := S2 c hcp hc2 (by simp [hc11]) (by rwa [hk])
    have hceq : c = 131 := S3 3 Nat.prime_three (by norm_num) (by decide)
      c hcP 131 g131 (by omega) (by norm_num)
    subst c
    exact S4 131 (by norm_num) (by norm_num) (by decide) (by rwa [hk]) 523 g523 (by norm_num)
  · have h3m : 3 ∣ 2 ^ padicValNat 2 n + 1 := three_dvd_two_pow_add_one (by omega)
    exact S4 3 Nat.prime_three (by norm_num) (by decide) h3m 131 g131 (by norm_num)
