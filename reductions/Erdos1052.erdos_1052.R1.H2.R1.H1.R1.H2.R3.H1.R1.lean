import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3

/-!
# Balance-source reduction for simple Mersenne prime divisors (Erdős #1052)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H1` (upper bound on simple Mersenne
prime divisors `p + 1 = 2 ^ k` dividing `n`) by routing `p ∈ P` through the unitary
balance identity `kernel_balance_one`.

- Every simple Mersenne prime `p = 2^k - 1 > 7` cannot divide `2^a + 1`
  (`mersenne_not_dvd_two_pow_add_one`) by binary-periodicity reduction modulo `p`.
- When `e = v_z(n)` is even, `p ∣ 1 + z^e` would force `p ≡ 1 (mod 4)`, contradicting
  `4 ∣ p + 1` for `k ≥ 2` (`mersenne_not_dvd_one_add_pow_even`).
- Thus any simple Mersenne prime `p > 7` must either divide `1 + z^e` with `e` odd (`H1`),
  or divide `q + 1` for another simple odd prime `q ∈ P` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one mod_four_of_dvd_one_add_pow_even)

lemma mersenne_not_dvd_two_pow_add_one {p k a : ℕ} (hk : 3 ≤ k) (hp : p + 1 = 2 ^ k) :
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

lemma mersenne_not_dvd_one_add_pow_even {p k z e : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hp_eq : p + 1 = 2 ^ k) (he : Even e) : ¬ p ∣ 1 + z ^ e := by
  intro hd
  have h4pow : 4 ≤ 2 ^ k :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
  have hm4 : p % 4 = 1 := mod_four_of_dvd_one_add_pow_even hp (by omega) he hd
  have hdvd4 : 4 ∣ p + 1 := ⟨2 ^ (k - 2), by
    rw [hp_eq, mul_comm, ← show 2 ^ 2 = 4 from rfl, ← pow_add]
    congr 1
    omega⟩
  obtain ⟨m, hm⟩ := hdvd4
  omega

/-- Cutoff for simple Mersenne primes dividing `1 + z ^ e` with `e` odd. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    Odd (n.factorization z) →
    ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p + 1 = 2 ^ (p + 1).factorization 2 → p ∣ 1 + z ^ n.factorization z → p ≤ B

/-- Cutoff for simple Mersenne primes dividing `q + 1` for some simple odd prime `q` of `n`. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p + 1 = 2 ^ (p + 1).factorization 2 →
      (∃ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p ∣ q + 1) →
      p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H1 := by
  rintro ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩
  refine ⟨max 7 (max B₁ B₂), ?_⟩
  intro n hn z hz hlo hhi hrep hmod h5 h7 p hp hmers
  by_cases hp7 : p ≤ 7
  · exact hp7.trans (le_max_left _ _)
  have hp_gt7 : 7 < p := lt_of_not_ge hp7
  have hzs := ((hrep z).mpr rfl).2.2
  have hzmem := Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzs, hn.2.ne'⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
    intro r hr hr2 hrz
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hf
    exact hrz ((hrep r).mp ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzmem (by omega) simple
  change ∀ q ∈ P, q.Prime ∧ q ≠ 2 at hP
  change (2 ^ n.factorization 2 + 1) * (1 + z ^ n.factorization z) * ∏ q ∈ P, (q + 1) =
    2 ^ (n.factorization 2 + 1) * z ^ n.factorization z * ∏ q ∈ P, q at E
  have hpp : p.Prime := (hP p hp).1
  have hk3 : 3 ≤ (p + 1).factorization 2 := by
    by_contra! hlt
    have hle : 2 ^ (p + 1).factorization 2 ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdvd_lhs : p ∣ (2 ^ n.factorization 2 + 1) * (1 + z ^ n.factorization z) * ∏ q ∈ P, (q + 1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun q => q) hp).mul_left _
  rcases (Nat.Prime.dvd_mul hpp).mp hdvd_lhs with h12 | hprod
  · rcases (Nat.Prime.dvd_mul hpp).mp h12 with hpow | hzpow
    · exact absurd hpow (mersenne_not_dvd_two_pow_add_one hk3 hmers)
    · rcases Nat.even_or_odd (n.factorization z) with heven | hodd
      · exact absurd hzpow (mersenne_not_dvd_one_add_pow_even hpp (by omega) hmers heven)
      · exact (hB₁ n hn z hz hlo hhi hrep hmod h5 h7 hodd p hp hmers hzpow).trans
          ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨q, hqP, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hprod
    exact (hB₂ n hn z hz hlo hhi hrep hmod h5 h7 p hp hmers ⟨q, hqP, hpq⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H1_R1
