import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

/-!
# 4-way structural split of the 53 obstruction indices in the 3-in-S family

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1` (where `3 ∈ S`, `3 ≤ S.card`,
and `n.factorization 3 % (2 * k) = k` for one of the 53 obstruction indices `k`) into four disjoint
families according to the smallest prime factor of `k`, lifting exact divisors of `1 + 3^d` into `n`:
- `H1`: the 6 even indices `[66, 110, 154, 286, 374, 418]` (`e(3) % 4 = 2`, forcing `5 ∣ n`, plus
  `k = 66 → 73 ∣ n`, `k = 110 → 5 ∈ S ∧ 1181 ∣ n`, `k = 154 → 29 ∣ n`, `k = 286 → 53 ∣ n ∧ 5501 ∣ n`,
  `11 ∣ k → 5501 ∣ n` for `k ∈ {286, 374, 418}`).
- `H2`: the 30 odd multiples of `3` (`e(3) % 6 = 3`, forcing `7 ∣ n`, plus `9 ∣ k → 19 ∣ n ∧ 37 ∣ n`,
  `5 ∣ k → 31 ∣ n ∧ 61 ∣ n`, `7 ∣ k → 7 ∈ S ∧ 43 ∣ n ∧ 547 ∣ n`, `11 ∣ k → 67 ∣ n ∧ 661 ∣ n`,
  `13 ∣ k → 79 ∣ n ∧ 157 ∣ n`).
- `H3`: the 9 odd multiples of `5` prime to `3` (`e(3) % 10 = 5`, forcing `61 ∣ n`, plus
  `25 ∣ k → 151 ∣ n`, `7 ∣ k → 547 ∣ n`, `17 ∣ k → 103 ∣ n ∧ 307 ∣ n`, `29 ∣ k → 523 ∣ n ∧ 6091 ∣ n`,
  `31 ∣ k → 6883 ∣ n`, `37 ∣ k → 18427 ∣ n`).
- `H4`: the 8 remaining biprimes `[391, 493, 629, 713, 851, 899, 1073, 1147]` (`Odd (e(3))`, with
  exact forced divisors from `{17, 29, 31, 37}`).

Every branch also receives `source_of_repeated` for every `z ∈ S`.
-/

namespace Erdos1052H1H1H1R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect
  one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul
  dvd_two_mul_of_src)

theorem mod_of_odd_quot {e k d : ℕ} (hek : e % (2 * k) = k) (hd : 2 * d ∣ 2 * k)
    (hdk : k % (2 * d) = d) : e % (2 * d) = d := by
  rw [← Nat.mod_mod_of_dvd e hd, hek, hdk]

theorem factor_dvd_n {n p r d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hmod : n.factorization p % (2 * d) = d) (hrd : r ∣ 1 + p ^ d) : r ∣ n := by
  have hppf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have h1 : r ∣ 1 + p ^ n.factorization p := hrd.trans (one_add_pow_dvd_of_odd_mul hmod)
  exact dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src h hppf h1)

theorem sq_dvd_n {n p r d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hmod : n.factorization p % (2 * d) = d) (hrd : r ^ 2 ∣ 1 + p ^ d) : r ^ 2 ∣ n := by
  have hppf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have h1 : r ^ 2 ∣ 1 + p ^ n.factorization p := hrd.trans (one_add_pow_dvd_of_odd_mul hmod)
  have hcop : Nat.Coprime (r ^ 2) 2 := (cop2 hr hr2).pow_left 2
  exact dvd_of_dvd_two_mul hcop (dvd_two_mul_of_src h hppf h1)

theorem source_of_repeated {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz2 : z ≠ 2) (hzsq : z ^ 2 ∣ n) :
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul h
  have hdvd : z ^ 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    hprod.symm ▸ Dvd.dvd.mul_left hzsq 2
  rw [← Finset.mul_prod_erase _ _ h2pf] at hdvd
  by_cases hother : ∃ p ∈ n.primeFactors.erase 2, z ∣ 1 + p ^ n.factorization p
  · obtain ⟨p, hpm, hzp⟩ := hother
    have ⟨hp2, hppf⟩ := Finset.mem_erase.mp hpm
    have hpz : p ≠ z := by
      intro hpzeq
      subst hpzeq
      have hpos := fact_pos hppf
      have hzd : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
      have hz1 : p ∣ 1 := (Nat.dvd_add_right hzd).mp (by rw [add_comm]; exact hzp)
      exact hz.one_lt.ne' (Nat.dvd_one.mp hz1)
    exact Or.inr ⟨p, hppf, hp2, hpz, hzp⟩
  · left
    have hcop_rest : Nat.Coprime (z ^ 2)
        (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) := by
      refine Nat.Coprime.pow_left 2 (Nat.Coprime.prod_right fun p hpm => ?_)
      exact (hz.coprime_iff_not_dvd).mpr (fun hd => hother ⟨p, hpm, hd⟩)
    have h2src : z ^ 2 ∣ 1 + 2 ^ n.factorization 2 := hcop_rest.dvd_of_dvd_mul_right hdvd
    rw [fact2_eq, add_comm] at h2src
    exact h2src

theorem dvd_18427_37 : 18427 ∣ 1 + 3 ^ 37 := by
  have h : (1 + 3 ^ 37) % 18427 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero h

theorem dvd_6883_31 : 6883 ∣ 1 + 3 ^ 31 := by
  have h : (1 + 3 ^ 31) % 6883 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero h

theorem dvd_523_29 : 523 ∣ 1 + 3 ^ 29 := by
  have h : (1 + 3 ^ 29) % 523 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero h

theorem dvd_6091_29 : 6091 ∣ 1 + 3 ^ 29 := by
  have h : (1 + 3 ^ 29) % 6091 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero h

theorem dvd_79_39 : 79 ∣ 1 + 3 ^ 39 := by
  have h : (1 + 3 ^ 39) % 79 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero h

theorem dvd_157_39 : 157 ∣ 1 + 3 ^ 39 := by
  have h : (1 + 3 ^ 39) % 157 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero h

theorem dvd_5501_22 : 5501 ∣ 1 + 3 ^ 22 := by
  have h : (1 + 3 ^ 22) % 5501 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero h

theorem dvd_53_26 : 53 ∣ 1 + 3 ^ 26 := by
  have h : (1 + 3 ^ 26) % 53 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero h

theorem dvd_151_25 : 151 ∣ 1 + 3 ^ 25 := by
  have h : (1 + 3 ^ 25) % 151 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero h

theorem dvd_67_33 : 67 ∣ 1 + 3 ^ 33 := by
  have h : (1 + 3 ^ 33) % 67 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero h

theorem dvd_661_33 : 661 ∣ 1 + 3 ^ 33 := by
  have h : (1 + 3 ^ 33) % 661 = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero h

theorem partition_53 : ∀ k ∈ ([
    45, 63, 66, 75, 99, 105, 110, 117, 153, 154, 165, 175, 195, 207, 255, 261,
    273, 279, 286, 333, 345, 374, 391, 418, 425, 429, 435, 465, 483, 493, 555,
    595, 609, 629, 663, 713, 759, 775, 777, 805, 851, 899, 925, 957, 1015,
    1073, 1085, 1131, 1147, 1209, 1221, 1295, 1443] : List ℕ),
    k ∈ ([66, 110, 154, 286, 374, 418] : List ℕ) ∨
    k ∈ ([45, 63, 75, 99, 105, 117, 153, 165, 195, 207, 255, 261, 273, 279, 333,
      345, 429, 435, 465, 483, 555, 609, 663, 759, 777, 957, 1131, 1209, 1221, 1443] : List ℕ) ∨
    k ∈ ([175, 425, 595, 775, 805, 925, 1015, 1085, 1295] : List ℕ) ∨
    k ∈ ([391, 493, 629, 713, 851, 899, 1073, 1147] : List ℕ) := by decide

theorem odd_dvd_step {k d : ℕ} (hkodd : k % 2 = 1) (hdpos : 0 < d) (hdk : d ∣ k) :
    2 * d ∣ 2 * k ∧ k % (2 * d) = d := by
  obtain ⟨m, rfl⟩ := hdk
  have hmodd : m % 2 = 1 := by
    have : (d * m) % 2 = 1 := hkodd
    by_contra hm
    obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
    rw [show d * (2 * j) = 2 * (d * j) by ring, Nat.mul_mod_right] at this
    omega
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
  refine ⟨⟨2 * j + 1, by ring⟩, ?_⟩
  rw [show d * (2 * j + 1) = d + 2 * d * j by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]

end Erdos1052H1H1H1R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([66, 110, 154, 286, 374, 418] : List ℕ), n.factorization 3 % (2 * k) = k ∧
      (k = 66 → 73 ∣ n) ∧ (k = 110 → 5 ∈ S ∧ 1181 ∣ n) ∧ (k = 154 → 29 ∣ n) ∧
      (k = 286 → 53 ∣ n) ∧ (11 ∣ k → 5501 ∣ n)) →
    n.factorization 3 % 4 = 2 → 5 ∣ n →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([45, 63, 75, 99, 105, 117, 153, 165, 195, 207, 255, 261, 273, 279, 333,
      345, 429, 435, 465, 483, 555, 609, 663, 759, 777, 957, 1131, 1209, 1221, 1443] : List ℕ),
      n.factorization 3 % (2 * k) = k ∧
      (9 ∣ k → 19 ∣ n ∧ 37 ∣ n) ∧ (5 ∣ k → 31 ∣ n ∧ 61 ∣ n) ∧
      (7 ∣ k → 7 ∈ S ∧ 43 ∣ n ∧ 547 ∣ n) ∧ (11 ∣ k → 67 ∣ n ∧ 661 ∣ n) ∧
      (13 ∣ k → 79 ∣ n ∧ 157 ∣ n)) →
    n.factorization 3 % 6 = 3 → 7 ∣ n →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([175, 425, 595, 775, 805, 925, 1015, 1085, 1295] : List ℕ),
      n.factorization 3 % (2 * k) = k ∧
      (25 ∣ k → 151 ∣ n) ∧ (7 ∣ k → 547 ∣ n) ∧ (17 ∣ k → 103 ∣ n ∧ 307 ∣ n) ∧
      (29 ∣ k → 523 ∣ n ∧ 6091 ∣ n) ∧ (31 ∣ k → 6883 ∣ n) ∧ (37 ∣ k → 18427 ∣ n)) →
    n.factorization 3 % 10 = 5 → 61 ∣ n →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H4 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([391, 493, 629, 713, 851, 899, 1073, 1147] : List ℕ),
      n.factorization 3 % (2 * k) = k ∧
      (17 ∣ k → 103 ∣ n ∧ 307 ∣ n ∧ 1021 ∣ n) ∧ (29 ∣ k → 523 ∣ n ∧ 6091 ∣ n) ∧
      (31 ∣ k → 6883 ∣ n) ∧ (37 ∣ k → 18427 ∣ n)) →
    n.factorization 3 % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ ⟨K3, h3⟩ ⟨K4, h4⟩
  refine ⟨max (max K1 K2) (max K3 K4), fun n h S hS h3S hcard3 ⟨k, hk, hek⟩ => ?_⟩
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hS 3).mp h3S).2.2
  have hsrc : ∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q := fun z hzm => by
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzm
    exact Erdos1052H1H1H1R1.source_of_repeated h hzp hz2 hzsq
  rcases Erdos1052H1H1H1R1.partition_53 k hk with hg1 | hg2 | hg3 | hg4
  · have hm4 : n.factorization 3 % 4 = 2 := by
      have h2d : 2 * 2 ∣ 2 * k ∧ k % (2 * 2) = 2 :=
        (show ∀ x ∈ ([66, 110, 154, 286, 374, 418] : List ℕ), 2 * 2 ∣ 2 * x ∧ x % (2 * 2) = 2 by decide) k hg1
      exact Erdos1052H1H1H1R1.mod_of_odd_quot hek h2d.1 h2d.2
    have h5n : 5 ∣ n := Erdos1052H1H1H1R1.factor_dvd_n (d := 2) h Nat.prime_three h3n
      (by norm_num) (by decide) hm4 (by norm_num)
    have h66 : k = 66 → 73 ∣ n := fun hEq => by
      subst hEq
      exact Erdos1052H1H1H1R1.factor_dvd_n (d := 6) h Nat.prime_three h3n (by norm_num) (by decide)
        (Erdos1052H1H1H1R1.mod_of_odd_quot hek (by decide) (by decide)) (by norm_num)
    have h110 : k = 110 → 5 ∈ S ∧ 1181 ∣ n := fun hEq => by
      subst hEq
      have hm20 := Erdos1052H1H1H1R1.mod_of_odd_quot (d := 10) hek (by decide) (by decide)
      exact ⟨(hS 5).mpr ⟨by norm_num, by decide,
          Erdos1052H1H1H1R1.sq_dvd_n (d := 10) h Nat.prime_three h3n (by norm_num) (by decide) hm20 (by norm_num)⟩,
        Erdos1052H1H1H1R1.factor_dvd_n (d := 10) h Nat.prime_three h3n (by norm_num) (by decide) hm20 (by norm_num)⟩
    have h154 : k = 154 → 29 ∣ n := fun hEq => by
      subst hEq
      exact Erdos1052H1H1H1R1.factor_dvd_n (d := 14) h Nat.prime_three h3n (by norm_num) (by decide)
        (Erdos1052H1H1H1R1.mod_of_odd_quot hek (by decide) (by decide)) (by norm_num)
    have h286 : k = 286 → 53 ∣ n := fun hEq => by
      subst hEq
      exact Erdos1052H1H1H1R1.factor_dvd_n (d := 26) h Nat.prime_three h3n (by norm_num) (by decide)
        (Erdos1052H1H1H1R1.mod_of_odd_quot hek (by decide) (by decide)) Erdos1052H1H1H1R1.dvd_53_26
    have h11k : 11 ∣ k → 5501 ∣ n := fun h11d => by
      have h22 : 2 * 22 ∣ 2 * k ∧ k % (2 * 22) = 22 :=
        (show ∀ x ∈ ([66, 110, 154, 286, 374, 418] : List ℕ), 11 ∣ x → 2 * 22 ∣ 2 * x ∧ x % (2 * 22) = 22 by decide) k hg1 h11d
      exact Erdos1052H1H1H1R1.factor_dvd_n (d := 22) h Nat.prime_three h3n (by norm_num) (by decide)
        (Erdos1052H1H1H1R1.mod_of_odd_quot hek h22.1 h22.2) Erdos1052H1H1H1R1.dvd_5501_22
    exact (h1 n h S hS h3S hcard3 ⟨k, hg1, hek, h66, h110, h154, h286, h11k⟩ hm4 h5n hsrc).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · have hkodd : k % 2 = 1 :=
      (show ∀ x ∈ ([45, 63, 75, 99, 105, 117, 153, 165, 195, 207, 255, 261, 273, 279, 333, 345, 429, 435, 465, 483, 555, 609, 663, 759, 777, 957, 1131, 1209, 1221, 1443] : List ℕ), x % 2 = 1 by decide) k hg2
    have h3k : 3 ∣ k :=
      (show ∀ x ∈ ([45, 63, 75, 99, 105, 117, 153, 165, 195, 207, 255, 261, 273, 279, 333, 345, 429, 435, 465, 483, 555, 609, 663, 759, 777, 957, 1131, 1209, 1221, 1443] : List ℕ), 3 ∣ x by decide) k hg2
    have hm6 : n.factorization 3 % 6 = 3 := by
      obtain ⟨h1, h2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h3k
      exact Erdos1052H1H1H1R1.mod_of_odd_quot hek h1 h2
    have h7n : 7 ∣ n := Erdos1052H1H1H1R1.factor_dvd_n (d := 3) h Nat.prime_three h3n
      (by norm_num) (by decide) hm6 (by norm_num)
    have h9k : 9 ∣ k → 19 ∣ n ∧ 37 ∣ n := fun h9d => by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h9d
      have hm18 := Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2
      exact ⟨Erdos1052H1H1H1R1.factor_dvd_n (d := 9) h Nat.prime_three h3n (by norm_num) (by decide) hm18 (by norm_num),
        Erdos1052H1H1H1R1.factor_dvd_n (d := 9) h Nat.prime_three h3n (by norm_num) (by decide) hm18 (by norm_num)⟩
    have h5k : 5 ∣ k → 31 ∣ n ∧ 61 ∣ n := fun h5d => by
      have h15 : 15 ∣ k := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3k h5d
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h15
      have hm30 := Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2
      exact ⟨Erdos1052H1H1H1R1.factor_dvd_n (d := 15) h Nat.prime_three h3n (by norm_num) (by decide) hm30 (by norm_num),
        Erdos1052H1H1H1R1.factor_dvd_n (d := 15) h Nat.prime_three h3n (by norm_num) (by decide) hm30 (by norm_num)⟩
    have h7k : 7 ∣ k → 7 ∈ S ∧ 43 ∣ n ∧ 547 ∣ n := fun h7d => by
      have h21 : 21 ∣ k := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3k h7d
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h21
      have hm42 := Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2
      exact ⟨(hS 7).mpr ⟨by norm_num, by decide,
          Erdos1052H1H1H1R1.sq_dvd_n (d := 21) h Nat.prime_three h3n (by norm_num) (by decide) hm42 (by norm_num)⟩,
        Erdos1052H1H1H1R1.factor_dvd_n (d := 21) h Nat.prime_three h3n (by norm_num) (by decide) hm42 (by norm_num),
        Erdos1052H1H1H1R1.factor_dvd_n (d := 21) h Nat.prime_three h3n (by norm_num) (by decide) hm42 (by norm_num)⟩
    have h11k : 11 ∣ k → 67 ∣ n ∧ 661 ∣ n := fun h11d => by
      have h33 : 33 ∣ k := (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3k h11d
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h33
      have hm66 := Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2
      exact ⟨Erdos1052H1H1H1R1.factor_dvd_n (d := 33) h Nat.prime_three h3n (by norm_num) (by decide) hm66 Erdos1052H1H1H1R1.dvd_67_33,
        Erdos1052H1H1H1R1.factor_dvd_n (d := 33) h Nat.prime_three h3n (by norm_num) (by decide) hm66 Erdos1052H1H1H1R1.dvd_661_33⟩
    have h13k : 13 ∣ k → 79 ∣ n ∧ 157 ∣ n := fun h13d => by
      have h39 : 39 ∣ k := (by decide : Nat.Coprime 3 13).mul_dvd_of_dvd_of_dvd h3k h13d
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h39
      have hm78 := Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2
      exact ⟨Erdos1052H1H1H1R1.factor_dvd_n (d := 39) h Nat.prime_three h3n (by norm_num) (by decide) hm78 Erdos1052H1H1H1R1.dvd_79_39,
        Erdos1052H1H1H1R1.factor_dvd_n (d := 39) h Nat.prime_three h3n (by norm_num) (by decide) hm78 Erdos1052H1H1H1R1.dvd_157_39⟩
    exact (h2 n h S hS h3S hcard3 ⟨k, hg2, hek, h9k, h5k, h7k, h11k, h13k⟩ hm6 h7n hsrc).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · have hkodd : k % 2 = 1 :=
      (show ∀ x ∈ ([175, 425, 595, 775, 805, 925, 1015, 1085, 1295] : List ℕ), x % 2 = 1 by decide) k hg3
    have h5k : 5 ∣ k :=
      (show ∀ x ∈ ([175, 425, 595, 775, 805, 925, 1015, 1085, 1295] : List ℕ), 5 ∣ x by decide) k hg3
    have hm10 : n.factorization 3 % 10 = 5 := by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h5k
      exact Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2
    have h61n : 61 ∣ n := Erdos1052H1H1H1R1.factor_dvd_n (d := 5) h Nat.prime_three h3n
      (by norm_num) (by decide) hm10 (by norm_num)
    have h25k : 25 ∣ k → 151 ∣ n := fun h25d => by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h25d
      exact Erdos1052H1H1H1R1.factor_dvd_n (d := 25) h Nat.prime_three h3n (by norm_num) (by decide)
        (Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2) Erdos1052H1H1H1R1.dvd_151_25
    have h7k : 7 ∣ k → 547 ∣ n := fun h7d => by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h7d
      exact Erdos1052H1H1H1R1.factor_dvd_n (d := 7) h Nat.prime_three h3n (by norm_num) (by decide)
        (Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2) (by norm_num)
    have h17k : 17 ∣ k → 103 ∣ n ∧ 307 ∣ n := fun h17d => by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h17d
      have hm34 := Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2
      exact ⟨Erdos1052H1H1H1R1.factor_dvd_n (d := 17) h Nat.prime_three h3n (by norm_num) (by decide) hm34 (by norm_num),
        Erdos1052H1H1H1R1.factor_dvd_n (d := 17) h Nat.prime_three h3n (by norm_num) (by decide) hm34 (by norm_num)⟩
    have h29k : 29 ∣ k → 523 ∣ n ∧ 6091 ∣ n := fun h29d => by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h29d
      have hm58 := Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2
      exact ⟨Erdos1052H1H1H1R1.factor_dvd_n (d := 29) h Nat.prime_three h3n (by norm_num) (by decide) hm58 Erdos1052H1H1H1R1.dvd_523_29,
        Erdos1052H1H1H1R1.factor_dvd_n (d := 29) h Nat.prime_three h3n (by norm_num) (by decide) hm58 Erdos1052H1H1H1R1.dvd_6091_29⟩
    have h31k : 31 ∣ k → 6883 ∣ n := fun h31d => by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h31d
      exact Erdos1052H1H1H1R1.factor_dvd_n (d := 31) h Nat.prime_three h3n (by norm_num) (by decide)
        (Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2) Erdos1052H1H1H1R1.dvd_6883_31
    have h37k : 37 ∣ k → 18427 ∣ n := fun h37d => by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h37d
      exact Erdos1052H1H1H1R1.factor_dvd_n (d := 37) h Nat.prime_three h3n (by norm_num) (by decide)
        (Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2) Erdos1052H1H1H1R1.dvd_18427_37
    exact (h3 n h S hS h3S hcard3 ⟨k, hg3, hek, h25k, h7k, h17k, h29k, h31k, h37k⟩ hm10 h61n hsrc).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have hkodd : k % 2 = 1 :=
      (show ∀ x ∈ ([391, 493, 629, 713, 851, 899, 1073, 1147] : List ℕ), x % 2 = 1 by decide) k hg4
    have hmodd : n.factorization 3 % 2 = 1 := by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step (d := 1) hkodd (by norm_num) (one_dvd k)
      exact Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2
    have h17k : 17 ∣ k → 103 ∣ n ∧ 307 ∣ n ∧ 1021 ∣ n := fun h17d => by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h17d
      have hm34 := Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2
      exact ⟨Erdos1052H1H1H1R1.factor_dvd_n (d := 17) h Nat.prime_three h3n (by norm_num) (by decide) hm34 (by norm_num),
        Erdos1052H1H1H1R1.factor_dvd_n (d := 17) h Nat.prime_three h3n (by norm_num) (by decide) hm34 (by norm_num),
        Erdos1052H1H1H1R1.factor_dvd_n (d := 17) h Nat.prime_three h3n (by norm_num) (by decide) hm34 (by norm_num)⟩
    have h29k : 29 ∣ k → 523 ∣ n ∧ 6091 ∣ n := fun h29d => by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h29d
      have hm58 := Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2
      exact ⟨Erdos1052H1H1H1R1.factor_dvd_n (d := 29) h Nat.prime_three h3n (by norm_num) (by decide) hm58 Erdos1052H1H1H1R1.dvd_523_29,
        Erdos1052H1H1H1R1.factor_dvd_n (d := 29) h Nat.prime_three h3n (by norm_num) (by decide) hm58 Erdos1052H1H1H1R1.dvd_6091_29⟩
    have h31k : 31 ∣ k → 6883 ∣ n := fun h31d => by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h31d
      exact Erdos1052H1H1H1R1.factor_dvd_n (d := 31) h Nat.prime_three h3n (by norm_num) (by decide)
        (Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2) Erdos1052H1H1H1R1.dvd_6883_31
    have h37k : 37 ∣ k → 18427 ∣ n := fun h37d => by
      obtain ⟨hd1, hd2⟩ := Erdos1052H1H1H1R1.odd_dvd_step hkodd (by norm_num) h37d
      exact Erdos1052H1H1H1R1.factor_dvd_n (d := 37) h Nat.prime_three h3n (by norm_num) (by decide)
        (Erdos1052H1H1H1R1.mod_of_odd_quot hek hd1 hd2) Erdos1052H1H1H1R1.dvd_18427_37
    exact (h4 n h S hS h3S hcard3 ⟨k, hg4, hek, h17k, h29k, h31k, h37k⟩ hmodd hsrc).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
