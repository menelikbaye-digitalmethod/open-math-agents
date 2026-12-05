import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1.R1.H2.R1
-- Uses the unitary-perfect Euler product on the prime q = 170557441 ∣ n together with the
-- small-prime prohibition (< 2100):
-- (1) Odd (v_q(n)) forces 11 ∣ 1 + q^(v_q(n)) ∣ 2*n → 11 ∣ n (impossible), so Even (v_q(n)) and q^2 ∣ n;
-- (2) v_q(n) % 8 = 4 forces 73 ∣ n, v_q(n) % 12 = 6 forces 13 ∣ n, and v_q(n) % 16 = 8 forces 17 ∣ n;
-- (3) upgrades v₂(n) ≥ 48 to v₂(n) ≥ 176 (closing v₂(n) ≤ 80 with A ≥ 80).
-- Splits the surviving exponents of 170557441 into v_q(n) % 4 = 2 ∧ ¬ 3 ∣ v_q(n) (H1) vs 16 ∣ v_q(n) (H2).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open scoped Classical

private theorem prime_170557441 : Nat.Prime 170557441 := by
  refine lucas_primality 170557441 (11 : ZMod 170557441) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 170557441 - 1 = [2 ^ 15, 3 ^ 1, 5 ^ 1, 347 ^ 1].prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441) ^ 85278720 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441) ^ 56852480 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441) ^ 34111488 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 347)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (11 : ZMod 170557441) ^ 491520 ≠ 1
    reduce_mod_char
    decide

private lemma dvd_one_add_pow_of_odd_mul {r q m k : ℕ} (hr : 2 ≤ r)
    (hmod : q ^ m % r = r - 1) :
    r ∣ 1 + q ^ (m * (2 * k + 1)) := by
  have hpow : q ^ (m * (2 * k + 1)) % r = r - 1 := by
    rw [pow_mul]
    induction k with
    | zero => simpa using hmod
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, pow_two]
      rw [Nat.mul_mod, ih, Nat.mul_mod (q ^ m) (q ^ m), hmod]
      have hsq : ((r - 1) * (r - 1)) % r = 1 := by
        have h1 : (r - 1) * (r - 1) = (r - 2) * r + 1 := by
          zify [show 1 ≤ r by omega, show 2 ≤ r by omega]
          ring
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsq, Nat.mod_eq_of_lt (by omega), mul_one]
  have : (1 + q ^ (m * (2 * k + 1))) % r = 0 := by
    rw [Nat.add_mod, hpow]
    have : (1 % r + (r - 1)) = r := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [this, Nat.mod_self]
  exact Nat.dvd_of_mod_eq_zero this

private lemma le_80_of_lt_176 {v : ℕ} (h32 : v % 32 = 16)
    (hnot3 : ¬ 3 ∣ v) (hnot7 : ¬ 7 ∣ v) (hlt : ¬ 176 ≤ v) :
    v ≤ 80 := by
  have hcases : v ≤ 80 ∨ v = 112 ∨ v = 144 := by omega
  rcases hcases with h | rfl | rfl
  · exact h
  · exact absurd (by decide) hnot7
  · exact absurd (by decide) hnot3

private lemma mod_16_eq_zero_of_constraints {e : ℕ} (hEven : Even e)
    (h4 : e % 4 ≠ 2) (h8 : e % 8 ≠ 4) (h16 : e % 16 ≠ 8) : e % 16 = 0 := by
  obtain ⟨k, hk⟩ := hEven
  omega

private lemma not_three_dvd_of_mod_4_2_ne_12_6 {e : ℕ}
    (h4 : e % 4 = 2) (h12 : e % 12 ≠ 6) : ¬ 3 ∣ e := by
  intro h3
  obtain ⟨m, hm⟩ := h3
  omega

private lemma exp_170557441_constraints {n : ℕ} (hUP : Erdos1052.IsUnitaryPerfect n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hqdvd : 170557441 ∣ n) :
    170557441 ^ 2 ∣ n ∧ Even (n.factorization 170557441) ∧
      ((n.factorization 170557441 % 4 = 2 ∧ ¬ 3 ∣ n.factorization 170557441) ∨
        16 ∣ n.factorization 170557441) := by
  have hnpos : 0 < n := hUP.2
  have hne : n ≠ 0 := by omega
  have hqmem : 170557441 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_170557441, hqdvd, hne⟩
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hUP
  have hfac_dvd : 1 + 170557441 ^ n.factorization 170557441 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ hqmem
  have hkill : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 2100 →
      r ≠ 3 → r ≠ 5 → r ≠ 7 → r ≠ 19 → r ≠ 31 → r ≠ 223 → r ≠ 607 →
      ¬ r ∣ 1 + 170557441 ^ n.factorization 170557441 := by
    intro r hr hr2 hrlt h3 h5 h7 h19 h31 h223 h607 hrdvd
    have hr2n : r ∣ 2 * n := hrdvd.trans hfac_dvd
    have hrn : r ∣ n := (hr.dvd_mul.mp hr2n).resolve_left (fun h => by
      have := Nat.le_of_dvd (by decide) h
      have := hr.two_le
      omega)
    have hmem := hsmall r hr hrn hrlt
    omega
  set e := n.factorization 170557441
  have he1 : 1 ≤ e := (prime_170557441.dvd_iff_one_le_factorization hne).mp hqdvd
  have hEven : Even e := by
    by_contra hnotEven
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnotEven
    have h11 : 11 ∣ 1 + 170557441 ^ e := by
      rw [hk, show 2 * k + 1 = 1 * (2 * k + 1) by omega]
      exact dvd_one_add_pow_of_odd_mul (by norm_num) (by norm_num)
    exact hkill 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h11
  have hq2 : 170557441 ^ 2 ∣ n := by
    obtain ⟨k, hk⟩ := hEven
    exact (prime_170557441.pow_dvd_iff_le_factorization hne).mpr (by omega)
  have hne8_4 : e % 8 ≠ 4 := by
    intro h4
    have heq : e = 4 * (2 * (e / 8) + 1) := by omega
    have hmod73 : 170557441 ^ 4 % 73 = 72 := by
      calc 170557441 ^ 4 % 73 = (170557441 % 73) ^ 4 % 73 := Nat.pow_mod 170557441 4 73
        _ = 22 ^ 4 % 73 := by rw [show 170557441 % 73 = 22 by norm_num]
        _ = 72 := by norm_num
    have h73 : 73 ∣ 1 + 170557441 ^ e := by
      rw [heq]
      exact dvd_one_add_pow_of_odd_mul (by norm_num) hmod73
    exact hkill 73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h73
  have hne12_6 : e % 12 ≠ 6 := by
    intro h6
    have heq : e = 6 * (2 * (e / 12) + 1) := by omega
    have hmod13 : 170557441 ^ 6 % 13 = 12 := by
      calc 170557441 ^ 6 % 13 = (170557441 % 13) ^ 6 % 13 := Nat.pow_mod 170557441 6 13
        _ = 2 ^ 6 % 13 := by rw [show 170557441 % 13 = 2 by norm_num]
        _ = 12 := by norm_num
    have h13 : 13 ∣ 1 + 170557441 ^ e := by
      rw [heq]
      exact dvd_one_add_pow_of_odd_mul (by norm_num) hmod13
    exact hkill 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h13
  have hne16_8 : e % 16 ≠ 8 := by
    intro h8
    have heq : e = 8 * (2 * (e / 16) + 1) := by omega
    have hmod17 : 170557441 ^ 8 % 17 = 16 := by
      calc 170557441 ^ 8 % 17 = (170557441 % 17) ^ 8 % 17 := Nat.pow_mod 170557441 8 17
        _ = 11 ^ 8 % 17 := by rw [show 170557441 % 17 = 11 by norm_num]
        _ = 16 := by norm_num
    have h17 : 17 ∣ 1 + 170557441 ^ e := by
      rw [heq]
      exact dvd_one_add_pow_of_odd_mul (by norm_num) hmod17
    exact hkill 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h17
  refine ⟨hq2, hEven, ?_⟩
  by_cases h4_2 : e % 4 = 2
  · exact Or.inl ⟨h4_2, not_three_dvd_of_mod_4_2_ne_12_6 h4_2 hne12_6⟩
  · exact Or.inr (Nat.dvd_of_mod_eq_zero (mod_16_eq_zero_of_constraints hEven h4_2 hne8_4 hne16_8))

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    341114881 ^ 2 ∣ n → Odd (n.factorization 341114881) →
    170557441 ^ 2 ∣ n → n.factorization 170557441 % 4 = 2 → ¬ 3 ∣ n.factorization 170557441 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    341114881 ^ 2 ∣ n → Odd (n.factorization 341114881) →
    170557441 ^ 2 ∣ n → 16 ∣ n.factorization 170557441 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max 80 (max A1 A2), ?_⟩
  intro n hUP hnsq S hS hSbound hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48
    hprod5 hS2 h32 h65537 h8192 hS3 hnot3 hnot7 h341sq h341odd h170dvd
  by_cases hv : 176 ≤ padicValNat 2 n
  · obtain ⟨h170sq, _, hcases⟩ := exp_170557441_constraints hUP hsmall h170dvd
    rcases hcases with ⟨hmod4, hnot3e⟩ | h16e
    · exact le_trans (hA1 n hUP hnsq S hS hSbound hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h607 hv hprod5 hS2 h32 h65537 h8192 hS3 hnot3 hnot7 h341sq h341odd h170sq hmod4 hnot3e)
        (le_trans (le_max_left A1 A2) (le_max_right 80 _))
    · exact le_trans (hA2 n hUP hnsq S hS hSbound hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h607 hv hprod5 hS2 h32 h65537 h8192 hS3 hnot3 hnot7 h341sq h341odd h170sq h16e)
        (le_trans (le_max_right A1 A2) (le_max_right 80 _))
  · exact le_trans (le_80_of_lt_176 h32 hnot3 hnot7 hv) (le_max_left 80 _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1
