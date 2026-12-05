import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-!
Source-dichotomy reduction for the 3-coprime, 2-mod-4 exponent branch with 5 repeated.
Characterizes 25 dividing 2^a + 1 as padicValNat 2 n congruent to 10 mod 20, forces 41
into S with its own 820-periodic source dichotomy on that branch, and classifies the
mandatory second source of 5 on the complementary branch into a simple prime congruent to
19 mod 30 or a repeated prime with constrained residue and exponent parity.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

-- Branch where 25 divides 2^a + 1: padicValNat 2 n is 10 mod 20, forcing 41 into S.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 41 ∈ S →
    (padicValNat 2 n % 820 = 410 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 41 ∧ 41 ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

-- Branch where 25 does not divide 2^a + 1 and 5 has a simple second source q = 19 mod 30.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 126 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    ¬ 5 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∈ S →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ q % 30 = 19 ∧ 19 ≤ q ∧ 5 ∣ 1 + q) →
    padicValNat 2 n ≤ A

-- Branch where 25 does not divide 2^a + 1 and 5 has a repeated second source q in S.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 126 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    ¬ 5 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∈ S →
    (∃ q ∈ S, q ≠ 5 ∧ 5 ∣ 1 + q ^ n.factorization q ∧
      (((q % 5 = 2 ∨ q % 5 = 3) ∧ n.factorization q % 4 = 2) ∨
        (q % 30 = 19 ∧ n.factorization q % 2 = 1 ∧ 3 ≤ n.factorization q))) →
    padicValNat 2 n ≤ A

-- Section 1. Periodicity of 2^a + 1 modulo 25 and modulo 1681.

lemma pow2_mod25 (a : ℕ) : (2 ^ a + 1) % 25 = (2 ^ (a % 20) + 1) % 25 := by
  conv_lhs => rw [← Nat.div_add_mod a 20]
  have h20 : (2 ^ (20 * (a / 20))) % 25 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  rw [pow_add, Nat.add_mod, Nat.mul_mod, h20, one_mul]
  simp

lemma dvd25_iff_mod20 {a : ℕ} (ha4 : a % 4 = 2) : 5 ^ 2 ∣ 2 ^ a + 1 ↔ a % 20 = 10 := by
  rw [show (5 ^ 2 : ℕ) = 25 from by norm_num, Nat.dvd_iff_mod_eq_zero, pow2_mod25]
  have hcheck : ∀ r : Fin 20, r.val % 4 = 2 → ((2 ^ r.val + 1) % 25 = 0 ↔ r.val = 10) := by
    decide +kernel
  exact hcheck ⟨a % 20, Nat.mod_lt _ (by norm_num)⟩ (by dsimp; omega)

lemma pow2_mod1681 (a : ℕ) : (2 ^ a + 1) % 1681 = (2 ^ (a % 820) + 1) % 1681 := by
  conv_lhs => rw [← Nat.div_add_mod a 820]
  have h820 : (2 ^ (820 * (a / 820))) % 1681 = 1 := by
    have base : (2 ^ 820) % 1681 = 1 := by
      rw [show (820 : ℕ) = 205 * 4 from rfl, pow_mul, Nat.pow_mod]
      norm_num
    rw [pow_mul, Nat.pow_mod, base, one_pow]
    norm_num
  rw [pow_add, Nat.add_mod, Nat.mul_mod, h820, one_mul]
  simp

lemma dvd1681_of_mod20 {a : ℕ} (ha20 : a % 20 = 10) (hd : 41 ^ 2 ∣ 2 ^ a + 1) :
    a % 820 = 410 := by
  rw [show (41 ^ 2 : ℕ) = 1681 from by norm_num, Nat.dvd_iff_mod_eq_zero, pow2_mod1681] at hd
  have hr20 : (a % 820) % 20 = 10 := by omega
  have hr_eq : a % 820 = 20 * ((a % 820) / 20) + 10 := by omega
  set k := (a % 820) / 20
  have hk_lt : k < 41 := by omega
  rw [hr_eq, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod] at hd
  rw [show 2 ^ 20 % 1681 = 1313 from by norm_num, show 2 ^ 10 % 1681 = 1024 from by norm_num] at hd
  have hd' : (1313 ^ k % 1681 * 1024 + 1) % 1681 = 0 := by
    simpa [Nat.add_mod, Nat.mul_mod] using hd
  have hcheck : ∀ j : Fin 41, (1313 ^ j.val % 1681 * 1024 + 1) % 1681 = 0 → j.val = 20 := by
    decide +kernel
  have hk20 : k = 20 := hcheck ⟨k, hk_lt⟩ hd'
  omega

-- Section 2. Classification of odd prime powers congruent to 4 modulo 5.

lemma pow_mod5_period {q : ℕ} (hq5 : q % 5 ≠ 0) (e : ℕ) :
    (1 + q ^ e) % 5 = (1 + (q % 5) ^ (e % 4)) % 5 := by
  have hq4 : ((q % 5) ^ 4) % 5 = 1 := by
    have hlt : q % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases h : q % 5 <;> simp_all
  conv_lhs => rw [← Nat.div_add_mod e 4]
  rw [Nat.add_mod, Nat.pow_mod q, pow_add, pow_mul, Nat.mul_mod,
    Nat.pow_mod ((q % 5) ^ 4), hq4, one_pow, show 1 % 5 = 1 from rfl, one_mul,
    Nat.mod_mod]
  simp

lemma five_dvd_one_add_pow_cases {q e : ℕ} (hq5 : q % 5 ≠ 0) (hd : 5 ∣ 1 + q ^ e) :
    ((q % 5 = 2 ∨ q % 5 = 3) ∧ e % 4 = 2) ∨ (q % 5 = 4 ∧ e % 2 = 1) := by
  rw [Nat.dvd_iff_mod_eq_zero, pow_mod5_period hq5] at hd
  have hcheck : ∀ r : Fin 5, ∀ c : Fin 4, r.val ≠ 0 → (1 + r.val ^ c.val) % 5 = 0 →
      ((r.val = 2 ∨ r.val = 3) ∧ c.val = 2) ∨ (r.val = 4 ∧ c.val % 2 = 1) := by
    decide
  have hres := hcheck ⟨q % 5, Nat.mod_lt _ (by norm_num)⟩ ⟨e % 4, Nat.mod_lt _ (by norm_num)⟩ hq5 hd
  dsimp at hres
  rcases hres with h1 | ⟨hr4, hc1⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hr4, by omega⟩

-- Section 3. Main reduction theorem.

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3),
    fun n h S hS hc hna h3n ha2 ha125 hsimp hq2 hz hcard hsrc ha4 h5S => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  by_cases ha20 : padicValNat 2 n % 20 = 10
  · have ha130 : 130 ≤ padicValNat 2 n := by omega
    have h2pf : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn0⟩
    have hd10 : 1 + 2 ^ 10 ∣ 1 + 2 ^ padicValNat 2 n :=
      one_add_pow_dvd_of_odd_mul (e0 := 10) ha20
    have hd41_pow : 41 ∣ 1 + 2 ^ n.factorization 2 := by
      rw [fact2_eq]
      exact (by norm_num : 41 ∣ 1 + 2 ^ 10).trans hd10
    have h41_2n : 41 ∣ 2 * n := dvd_two_mul_of_src h h2pf hd41_pow
    have h41n : 41 ∣ n := dvd_of_dvd_two_mul (cop2 (by norm_num) (by norm_num)) h41_2n
    have h41pf : 41 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, h41n, hn0⟩
    have h41_even : n.factorization 41 % 2 = 0 := hq2 41 h41pf (by norm_num)
    have h41_pos : 1 ≤ n.factorization 41 := fact_pos h41pf
    have h41_ge2 : 2 ≤ n.factorization 41 := by omega
    have h41_sq : 41 ^ 2 ∣ n :=
      ((Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hn0).mpr h41_ge2)
    have h41S : 41 ∈ S := (hS 41).mpr ⟨by norm_num, by norm_num, h41_sq⟩
    have h41_dich : padicValNat 2 n % 820 = 410 ∨
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 41 ∧ 41 ∣ 1 + q ^ n.factorization q := by
      rcases hsrc 41 h41S with hd1681 | hq41
      · exact Or.inl (dvd1681_of_mod20 ha20 hd1681)
      · exact Or.inr hq41
    exact (h1 n h S hS hc hna h3n ha130 hsimp hq2 hz hcard hsrc ha20 h5S h41S h41_dich).trans
      (le_max_left _ _)
  · have ha126 : 126 ≤ padicValNat 2 n := by omega
    have hnot25 : ¬ 5 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 :=
      fun hd25 => ha20 ((dvd25_iff_mod20 ha4).mp hd25)
    rcases hsrc 5 h5S with hd25 | ⟨q, hqpf, hq2_ne, hq5_ne, h5q⟩
    · exact absurd hd25 hnot25
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hq_odd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2_ne
    have hq3_ne : q ≠ 3 := fun heq => h3n (heq ▸ Nat.dvd_of_mem_primeFactors hqpf)
    have hq5_mod : q % 5 ≠ 0 := fun h0 =>
      hq5_ne ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hqp).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
    by_cases hqS : q ∈ S
    · have hcases := five_dvd_one_add_pow_cases hq5_mod h5q
      have hrep : (((q % 5 = 2 ∨ q % 5 = 3) ∧ n.factorization q % 4 = 2) ∨
          (q % 30 = 19 ∧ n.factorization q % 2 = 1 ∧ 3 ≤ n.factorization q)) := by
        rcases hcases with hleft | ⟨hq5_4, he_odd⟩
        · exact Or.inl hleft
        · right
          have hq3_not0 : q % 3 ≠ 0 := fun h0 =>
            hq3_ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp
              (Nat.dvd_of_mod_eq_zero h0)).symm
          have hq3_not2 : q % 3 ≠ 2 := fun h2 => by
            have := hq2 q hqpf h2
            omega
          have hqsq : q ^ 2 ∣ n := ((hS q).mp hqS).2.2
          have he_ge2 : 2 ≤ n.factorization q :=
            (hqp.pow_dvd_iff_le_factorization hn0).mp hqsq
          exact ⟨by omega, he_odd, by omega⟩
      exact (h3 n h S hS hc hna h3n ha126 hsimp hq2 hz hcard hsrc ha4 ha20 hnot25 h5S
        ⟨q, hqS, hq5_ne, h5q, hrep⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have hnot_sq : ¬ q ^ 2 ∣ n := fun hsq => hqS ((hS q).mpr ⟨hqp, hq2_ne, hsq⟩)
      have hnot_ge2 : ¬ 2 ≤ n.factorization q :=
        fun hge => hnot_sq ((hqp.pow_dvd_iff_le_factorization hn0).mpr hge)
      have he_pos : 1 ≤ n.factorization q := fact_pos hqpf
      have he1 : n.factorization q = 1 := by omega
      have hq3_1 : q % 3 = 1 := hsimp q hqpf hq2_ne he1
      have h5q1 : 5 ∣ 1 + q := by simpa [he1] using h5q
      have hq30 : q % 30 = 19 := by omega
      have hq19 : 19 ≤ q := by omega
      exact (h2 n h S hS hc hna h3n ha126 hsimp hq2 hz hcard hsrc ha4 ha20 hnot25 h5S
        ⟨q, hqpf, hqS, he1, hq30, hq19, h5q1⟩).trans
        ((le_max_left _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
