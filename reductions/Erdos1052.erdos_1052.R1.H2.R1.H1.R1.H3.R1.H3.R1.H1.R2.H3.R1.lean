import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H3.R1
-- Exact mod-257^2 LTE dichotomy on a % 16 = 8 separating simple q = 257 (with parity and
-- c != 257 kernel forcing) from squared 257 in S with 257 | a (a % 4112 = 2056)
-- vs squared 257 in S with ¬ 257 | a (forcing cross-prime source p != 2, 3, 257).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2 (sq_dvd_seed_of_dvd_exp)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q = 257) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 16 = 8 →
    n.primeFactors.card % 2 = 1 → ¬ 257 ∣ padicValNat 2 n → 257 ∉ S →
    (∀ c, c.Prime → c % 3 = 2 → c ≠ 257 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q ≠ 257) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 4112 = 2056 → 257 ∈ S → 257 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      q ≠ 257) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 16 = 8 → ¬ 257 ∣ padicValNat 2 n → 257 ∈ S →
    ¬ 257 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 257 ∧ 257 ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem zmod_sub_one_pow (q k : ℕ) :
    ((q : ZMod (q ^ 2)) - 1) ^ k =
      (-1 : ZMod (q ^ 2)) ^ k * (1 - (k : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) := by
  have hq2 : (q : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) = 0 := by
    have : ((q ^ 2 : ℕ) : ZMod (q ^ 2)) = 0 := ZMod.natCast_self (q ^ 2)
    push_cast at this
    linear_combination this
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ ((q : ZMod (q ^ 2)) - 1) k, ih, pow_succ (-1 : ZMod (q ^ 2)) k]
    push_cast
    linear_combination -((-1 : ZMod (q ^ 2)) ^ k * (k : ZMod (q ^ 2))) * hq2

theorem dvd_exp_of_sq_dvd_seed {a : ℕ} (ha16 : a % 16 = 8) (hdvd : 257 ^ 2 ∣ 2 ^ a + 1) :
    257 ∣ a := by
  set k := a / 8
  have ha_eq : a = 8 * k := by omega
  have hk_odd : Odd k := ⟨a / 16, by omega⟩
  have hcast : ((2 ^ 8 : ℕ) : ZMod (257 ^ 2)) = (256 : ZMod (257 ^ 2)) := by norm_num
  have hzero : ((2 ^ a + 1 : ℕ) : ZMod (257 ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hpow : ((2 ^ a : ℕ) : ZMod (257 ^ 2)) = (256 : ZMod (257 ^ 2)) ^ k := by
    rw [ha_eq, pow_mul, Nat.cast_pow, hcast]
  have hzpow := zmod_sub_one_pow 257 k
  norm_num at hzpow
  rw [Nat.cast_add, Nat.cast_one, hpow, hzpow, hk_odd.neg_one_pow] at hzero
  have hkq : ((k * 257 : ℕ) : ZMod (257 ^ 2)) = 0 := by
    push_cast
    linear_combination hzero
  have hdvd2 : 257 ^ 2 ∣ k * 257 := (ZMod.natCast_eq_zero_iff _ _).mp hkq
  have hdvd1 : 257 ∣ k := by
    rcases hdvd2 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    nlinarith
  exact hdvd1.trans ⟨8, by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n hn S hS hcard hna h3 h2a hq_ex hsrc hqr2 hqr72 ha16 => ?_⟩
  obtain ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, _, _, hpar, hqa, h257or, h257par⟩ := hq_ex
  have hn0 : n ≠ 0 := hn.2.ne'
  have h257dvd : 257 ∣ 2 ^ padicValNat 2 n + 1 := by
    have h1 := (by norm_num : 257 ∣ 1 + 2 ^ 8).trans (one_add_pow_dvd_of_odd_mul (e0 := 8) ha16)
    rwa [Nat.add_comm] at h1
  rcases h257or with rfl | h257S
  · have hpar_odd : n.primeFactors.card % 2 = 1 := by
      by_contra hev
      have hev0 : n.primeFactors.card % 2 = 0 := by omega
      have hmod := hpar.mp hev0
      rw [hqe1, pow_one] at hmod
      omega
    have hnot257a : ¬ 257 ∣ padicValNat 2 n := hqa h257dvd
    have h257notS : 257 ∉ S := fun hmem => by
      have hsq : 257 ^ 2 ∣ n := ((hS 257).mp hmem).2.2
      have hle : 2 ≤ n.factorization 257 := ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization hn0).mp hsq
      omega
    have hcall257 : ∀ c, c.Prime → c % 3 = 2 → c ≠ 257 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S := by
      intro c hcp hc3 hc257 hcd
      rcases hcall c hcp hc3 hcd with rfl | hcS
      · exact absurd rfl hc257
      · exact hcS
    exact (hA1 n hn S hS hcard hna h3 h2a ⟨257, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, hpar, hqa, rfl⟩
      hsrc hqr2 hqr72 ha16 hpar_odd hnot257a h257notS hcall257).trans (le_max_left _ _)
  · have hq257 : q ≠ 257 := by
      rintro rfl
      have hsq : 257 ^ 2 ∣ n := ((hS 257).mp h257S).2.2
      have hle : 2 ≤ n.factorization 257 := ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization hn0).mp hsq
      omega
    by_cases h257a : 257 ∣ padicValNat 2 n
    · have ha4112 : padicValNat 2 n % 4112 = 2056 := by omega
      have hsq257 : 257 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
        have h1 := sq_dvd_seed_of_dvd_exp (by norm_num) (by norm_num) h257dvd h257a
        rwa [Nat.add_comm] at h1
      exact (hA2 n hn S hS hcard hna h3 h2a ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, hpar, hqa, hq257⟩
        hsrc hqr2 hqr72 ha4112 h257S hsq257).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hnot_sq257 : ¬ 257 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 := fun hsq =>
        h257a (dvd_exp_of_sq_dvd_seed ha16 hsq)
      have hsrc257 : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 257 ∧ 257 ∣ 1 + p ^ n.factorization p := by
        rcases hsrc 257 h257S with hsq | ⟨p, hppf, hp2, hp257, h257p⟩
        · exact absurd hsq hnot_sq257
        · refine ⟨p, hppf, hp2, ?_, hp257, h257p⟩
          rintro rfl
          rw [h3, pow_one] at h257p
          omega
      exact (hA3 n hn S hS hcard hna h3 h2a ⟨q, hqpf, hq3, hq9, hqe1, hquniq, hcex, hcall, hpar, hqa, hq257⟩
        hsrc hqr2 hqr72 ha16 h257a h257S hnot_sq257 hsrc257).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1
