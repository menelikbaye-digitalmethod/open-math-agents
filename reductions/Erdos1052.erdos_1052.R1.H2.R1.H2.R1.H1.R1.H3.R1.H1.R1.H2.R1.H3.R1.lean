import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-! Forces a repeated large prime and splits the remaining exponent bound into two branches. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3.R1: one of the two large primes must be repeated.
-- Credit: @jjbaloo2023. Arithmetic observation: team note #247328.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
open Erdos1052H3H1H2R1

set_option maxHeartbeats 2000000 in
theorem prime_Q : Nat.Prime 61913992548481 := by
  refine lucas_primality 61913992548481 (11 : ZMod 61913992548481) ?_ (fun q hq hd => ?_)
  · exact zmod_pow_one_bits (p := 61913992548481) (a := 11) (e := 61913992548480)
      [true, true, true, false, false, false, false, true, false, false, true, true, true, true, false, true, true, true, true, false, false, true, true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, false] (by decide) (by decide)
  · have e : 61913992548481 - 1 = 2 ^ 7 * (3 * (5 * (31 * (661 * 1573709)))) := by norm_num
    rw [e] at hd
    rcases hq.dvd_mul.mp hd with hr | hd
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hr)]
      exact zmod_pow_ne_one_bits (p := 61913992548481) (a := 11) (e := 30956996274240)
        [true, true, true, false, false, false, false, true, false, false, true, true, true, true, false, true, true, true, true, false, false, true, true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false] (by decide) (by decide)
    · 
      rcases hq.dvd_mul.mp hd with hr | hd
      · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hr)]
        exact zmod_pow_ne_one_bits (p := 61913992548481) (a := 11) (e := 20637997516160)
          [true, false, false, true, false, true, true, false, false, false, true, false, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false] (by decide) (by decide)
      · 
        rcases hq.dvd_mul.mp hd with hr | hd
        · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hr)]
          exact zmod_pow_ne_one_bits (p := 61913992548481) (a := 11) (e := 12382798509696)
            [true, false, true, true, false, true, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false, true, false, false, true, true, true, false, false, true, true, true, false, true, true, false, true, false, false, false, false, false, false, false] (by decide) (by decide)
        · 
          rcases hq.dvd_mul.mp hd with hr | hd
          · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hr)]
            exact zmod_pow_ne_one_bits (p := 61913992548481) (a := 11) (e := 1997225566080)
              [true, true, true, false, true, false, false, false, true, false, false, false, false, false, false, true, true, true, true, true, false, true, false, true, true, true, false, false, true, true, true, true, true, true, false, false, false, false, false, false, false] (by decide) (by decide)
          · 
            rcases hq.dvd_mul.mp hd with hr | hd
            · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hr)]
              exact zmod_pow_ne_one_bits (p := 61913992548481) (a := 11) (e := 93667159680)
                [true, false, true, false, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, false, true, false, false, false, false, false, false, false] (by decide) (by decide)
            · 
              rw [(Nat.prime_dvd_prime_iff_eq hq prime_1573709).mp (hd)]
              exact zmod_pow_ne_one_bits (p := 61913992548481) (a := 11) (e := 39342720)
                [true, false, false, true, false, true, true, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, false, false, false, false] (by decide) (by decide)


theorem simple_of_not_repeated {n p : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) (hnot : p ∉ S) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hpn
  have hsmall : ¬ 2 ≤ n.factorization p := by
    intro hge
    exact hnot ((hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn).mpr hge⟩)
  omega

-- Formalizes the arithmetic observation in team note #247328.
theorem forced_repeated_pair {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hmod : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q)
    (hP : 123827985096961 ∣ n) : 123827985096961 ∈ S ∨ 61913992548481 ∈ S := by
  by_cases hpS : 123827985096961 ∈ S
  · exact Or.inl hpS
  right
  by_contra hqS
  have hp1 := simple_of_not_repeated h.2.ne' prime_123827985096961 (by decide) hP hS hpS
  have hQ : 61913992548481 ∣ n := dvd_n_of_pow_add_one (d := 1) h
    prime_123827985096961 hP prime_Q (by decide) (by simp [hp1]) (by norm_num)
  have hq1 := simple_of_not_repeated h.2.ne' prime_Q (by decide) hQ hS hqS
  have h5471 : 5471 ∣ n := dvd_n_of_pow_add_one (d := 1) h
    prime_Q hQ (by norm_num) (by decide) (by simp [hq1]) (by norm_num)
  have hbad := (hmod 5471 (by norm_num) (by decide) (by decide) (by decide) h5471).2.2
  omega

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card ≤ 4 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    (64 ∣ padicValNat 2 n ∨
      (padicValNat 2 n % 32 = 16 ∧ 65537 ∣ n ∧ 0 < n.factorization 65537 ∧ 128 ∣ n.factorization 65537)) →
    (padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ ¬ 17 ∣ padicValNat 2 n) →
    (padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n) →
    n.factorization 3967 % 8 = 4 →
    123827985096961 ∣ n → ¬ 7 ∣ n.factorization 3967 →
    123827985096961 ∈ S →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card ≤ 4 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    (64 ∣ padicValNat 2 n ∨
      (padicValNat 2 n % 32 = 16 ∧ 65537 ∣ n ∧ 0 < n.factorization 65537 ∧ 128 ∣ n.factorization 65537)) →
    (padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ ¬ 17 ∣ padicValNat 2 n) →
    (padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n) →
    n.factorization 3967 % 8 = 4 →
    123827985096961 ∣ n → ¬ 7 ∣ n.factorization 3967 →
    123827985096961 ∉ S → 61913992548481 ∈ S →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hns S hS hge hadm h3 h5 h7 h19 h31 h223 h607 h3967 hcard hsmall hmod hcase hfor32 hfor128 hexp hP hnot7
  by_cases hpS : 123827985096961 ∈ S
  · exact (h1 n hn hns S hS hge hadm h3 h5 h7 h19 h31 h223 h607 h3967 hcard hsmall hmod hcase hfor32 hfor128 hexp hP hnot7 hpS).trans (le_max_left A1 A2)
  · have hqS := (forced_repeated_pair hn hS hmod hP).resolve_left hpS
    exact (h2 n hn hns S hS hge hadm h3 h5 h7 h19 h31 h223 h607 h3967 hcard hsmall hmod hcase hfor32 hfor128 hexp hP hnot7 hpS hqS).trans (le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
