import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

/-!
# 4-way active-index split of the obstruction-free 3-in-S family

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2` (where `3 ∈ S`, some index
`d ∈ {6, 8, ..., 39}` satisfies `e(3) % (2 * d) = d`, and all 53 obstruction indices are excluded)
into four disjoint residue families, lifting exact prime divisors of `1 + 3^d` and translating the
53-index exclusions into non-divisibility rules on `e(3)`:
- `H1`: `d ∈ [8, 12, 16, 20, 28, 32]` (`4 ∣ e(3)`, forcing `17, 193` for `d = 8`, `41` for
  `d ∈ {12, 20, 28}`, `6481` for `d = 12`).
- `H2`: `d ∈ [6, 10, 14, 22, 26, 34, 38]` (`e(3) % 4 = 2`, forcing `5 ∣ n`, plus exact divisors
  `73, 5 ∈ S ∧ 1181, 29, 5501, 53`, and `d = 22 → ∀ q ∈ {3, 5, 7, 13, 17, 19}, ¬ q ∣ e(3)` from
  the excluded obstruction indices `66, 110, 154, 286, 374, 418`).
- `H3`: `d ∈ [9, 15, 21, 33, 39]` (`e(3) % 6 = 3`, forcing `7 ∣ n`, plus exact divisors
  `19 ∧ 37`, `31 ∧ 61`, `7 ∈ S ∧ 43 ∧ 547`, `67 ∧ 661`, `79 ∧ 157`).
- `H4`: `d ∈ [17, 23, 25, 29, 31, 35, 37]` (`Odd (e(3))`, forcing exact divisors
  `103 ∧ 307 ∧ 1021`, `61 ∧ 151`, `523 ∧ 6091`, `6883`, `61 ∧ 547`, `18427`, plus incompatibility
  rules: `d = 37` excludes all of `{17, 23, 25, 29, 31, 35}` and `d = 35` excludes all of
  `{17, 23, 25, 29, 31, 37}`).

Every branch also receives `source_of_repeated` for every `z ∈ S`.
-/

namespace Erdos1052H1H1H2R1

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

theorem not_dvd_of_mod_mul {e b d : ℕ} (hmod : e % (2 * b) = b) (hdodd : d % 2 = 1)
    (hforb : e % (2 * (b * d)) ≠ b * d) (hcop : Nat.Coprime b d) (hb : 0 < b) : ¬ d ∣ e := by
  intro hde
  apply hforb
  have hba : b ∣ e := by
    have hdiv := Nat.div_add_mod e (2 * b)
    rw [hmod] at hdiv
    exact ⟨2 * (e / (2 * b)) + 1, by linarith⟩
  have hbd : b * d ∣ e := hcop.mul_dvd_of_dvd_of_dvd hba hde
  obtain ⟨k, hk⟩ := hbd
  have hkodd : k % 2 = 1 := by
    by_contra hkev
    obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
    have h0 : e % (2 * b) = 0 := by
      rw [hk, show b * d * (2 * r) = (2 * b) * (d * r) by ring, Nat.mul_mod_right]
    omega
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  have hbdpos : 0 < b * d := Nat.mul_pos hb (by omega)
  rw [hk, show b * d * (2 * j + 1) = b * d + 2 * (b * d) * j by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem odd_not_dvd_lcm {e a b : ℕ} (ha : e % (2 * a) = a) (haodd : a % 2 = 1)
    (hbodd : b % 2 = 1) (hbpos : 0 < b) (hlcm : e % (2 * Nat.lcm a b) ≠ Nat.lcm a b) :
    ¬ b ∣ e := by
  intro hbe
  apply hlcm
  have hae : a ∣ e := by
    have hdiv := Nat.div_add_mod e (2 * a)
    rw [ha] at hdiv
    exact ⟨2 * (e / (2 * a)) + 1, by linarith⟩
  have hle : Nat.lcm a b ∣ e := Nat.lcm_dvd hae hbe
  obtain ⟨k, hk⟩ := hle
  have hleodd : e % 2 = 1 := by
    have hdiv := Nat.div_add_mod e (2 * a)
    rw [ha] at hdiv
    have h2 : (2 * a * (e / (2 * a))) % 2 = 0 := by
      rw [show 2 * a * (e / (2 * a)) = 2 * (a * (e / (2 * a))) by ring, Nat.mul_mod_right]
    omega
  have hkodd : k % 2 = 1 := by
    by_contra hkev
    obtain ⟨r, rfl⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
    rw [hk, show Nat.lcm a b * (2 * r) = 2 * (Nat.lcm a b * r) by ring, Nat.mul_mod_right] at hleodd
    omega
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  have hlpos : 0 < Nat.lcm a b := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  rw [hk, show Nat.lcm a b * (2 * j + 1) = Nat.lcm a b + 2 * Nat.lcm a b * j by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem dvd_18427_37 : 18427 ∣ 1 + 3 ^ 37 := Nat.dvd_of_mod_eq_zero (by decide)
theorem dvd_6883_31 : 6883 ∣ 1 + 3 ^ 31 := Nat.dvd_of_mod_eq_zero (by decide)
theorem dvd_523_29 : 523 ∣ 1 + 3 ^ 29 := Nat.dvd_of_mod_eq_zero (by decide)
theorem dvd_6091_29 : 6091 ∣ 1 + 3 ^ 29 := Nat.dvd_of_mod_eq_zero (by decide)
theorem dvd_79_39 : 79 ∣ 1 + 3 ^ 39 := Nat.dvd_of_mod_eq_zero (by decide)
theorem dvd_157_39 : 157 ∣ 1 + 3 ^ 39 := Nat.dvd_of_mod_eq_zero (by decide)
theorem dvd_5501_22 : 5501 ∣ 1 + 3 ^ 22 := Nat.dvd_of_mod_eq_zero (by decide)
theorem dvd_53_26 : 53 ∣ 1 + 3 ^ 26 := Nat.dvd_of_mod_eq_zero (by decide)
theorem dvd_151_25 : 151 ∣ 1 + 3 ^ 25 := Nat.dvd_of_mod_eq_zero (by decide)
theorem dvd_67_33 : 67 ∣ 1 + 3 ^ 33 := Nat.dvd_of_mod_eq_zero (by decide)
theorem dvd_661_33 : 661 ∣ 1 + 3 ^ 33 := Nat.dvd_of_mod_eq_zero (by decide)

theorem partition_25 : ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
    d ∈ ([8, 12, 16, 20, 28, 32] : List ℕ) ∨
    d ∈ ([6, 10, 14, 22, 26, 34, 38] : List ℕ) ∨
    d ∈ ([9, 15, 21, 33, 39] : List ℕ) ∨
    d ∈ ([17, 23, 25, 29, 31, 35, 37] : List ℕ) := by decide

end Erdos1052H1H1H2R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 2 ≤ S.card →
    4 ∣ n.factorization 3 →
    (∃ d ∈ ([8, 12, 16, 20, 28, 32] : List ℕ), n.factorization 3 % (2 * d) = d ∧
      (d = 8 → 17 ∣ n ∧ 193 ∣ n) ∧ (d = 12 → 41 ∣ n ∧ 6481 ∣ n) ∧
      (d = 20 → 41 ∣ n) ∧ (d = 28 → 41 ∣ n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 2 ≤ S.card →
    n.factorization 3 % 4 = 2 → 5 ∣ n →
    (∃ d ∈ ([6, 10, 14, 22, 26, 34, 38] : List ℕ), n.factorization 3 % (2 * d) = d ∧
      (d = 6 → 73 ∣ n) ∧ (d = 10 → 5 ∈ S ∧ 1181 ∣ n) ∧ (d = 14 → 29 ∣ n) ∧
      (d = 22 → 5501 ∣ n ∧ ∀ q ∈ ([3, 5, 7, 13, 17, 19] : List ℕ), ¬ q ∣ n.factorization 3) ∧
      (d = 26 → 53 ∣ n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 2 ≤ S.card →
    n.factorization 3 % 6 = 3 → 7 ∣ n →
    (∃ d ∈ ([9, 15, 21, 33, 39] : List ℕ), n.factorization 3 % (2 * d) = d ∧
      (d = 9 → 19 ∣ n ∧ 37 ∣ n) ∧ (d = 15 → 31 ∣ n ∧ 61 ∣ n) ∧
      (d = 21 → 7 ∈ S ∧ 43 ∣ n ∧ 547 ∣ n) ∧ (d = 33 → 67 ∣ n ∧ 661 ∣ n) ∧
      (d = 39 → 79 ∣ n ∧ 157 ∣ n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H4 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 2 ≤ S.card →
    n.factorization 3 % 2 = 1 →
    (∃ d ∈ ([17, 23, 25, 29, 31, 35, 37] : List ℕ), n.factorization 3 % (2 * d) = d ∧
      (d = 17 → 103 ∣ n ∧ 307 ∣ n ∧ 1021 ∣ n) ∧ (d = 25 → 61 ∣ n ∧ 151 ∣ n) ∧
      (d = 29 → 523 ∣ n ∧ 6091 ∣ n) ∧ (d = 31 → 6883 ∣ n) ∧
      (d = 35 → 61 ∣ n ∧ 547 ∣ n ∧ ∀ q ∈ ([17, 23, 25, 29, 31, 37] : List ℕ), ¬ q ∣ n.factorization 3) ∧
      (d = 37 → 18427 ∣ n ∧ ∀ q ∈ ([17, 23, 25, 29, 31, 35] : List ℕ), ¬ q ∣ n.factorization 3)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ ⟨K3, h3⟩ ⟨K4, h4⟩
  refine ⟨max (max K1 K2) (max K3 K4), fun n h S hS h3S hcard2 hact hexcl => ?_⟩
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hS 3).mp h3S).2.2
  have hsrc : ∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q := fun z hzm => by
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzm
    exact Erdos1052H1H1H2R1.source_of_repeated h hzp hz2 hzsq
  have hex : ∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d := by
    by_contra hno
    apply hact
    intro d hd hmod
    exact hno ⟨d, hd, hmod⟩
  obtain ⟨d, hd, hed⟩ := hex
  rcases Erdos1052H1H1H2R1.partition_25 d hd with hg1 | hg2 | hg3 | hg4
  · have h4d : 4 ∣ n.factorization 3 := by
      have h4k : 4 ∣ d := (show ∀ x ∈ ([8, 12, 16, 20, 28, 32] : List ℕ), 4 ∣ x by decide) d hg1
      have h42d : 4 ∣ 2 * d := dvd_mul_of_dvd_right h4k 2
      have : n.factorization 3 % 4 = d % 4 := by rw [← Nat.mod_mod_of_dvd _ h42d, hed]
      have : d % 4 = 0 := Nat.mod_eq_zero_of_dvd h4k
      omega
    have h8 : d = 8 → 17 ∣ n ∧ 193 ∣ n := fun hEq => by
      subst hEq
      exact ⟨Erdos1052H1H1H2R1.factor_dvd_n (d := 8) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num),
        Erdos1052H1H1H2R1.factor_dvd_n (d := 8) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num)⟩
    have h12 : d = 12 → 41 ∣ n ∧ 6481 ∣ n := fun hEq => by
      subst hEq
      exact ⟨Erdos1052H1H1H2R1.factor_dvd_n (d := 12) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num),
        Erdos1052H1H1H2R1.factor_dvd_n (d := 12) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num)⟩
    have h20 : d = 20 → 41 ∣ n := fun hEq => by
      subst hEq
      exact Erdos1052H1H1H2R1.factor_dvd_n (d := 4) h Nat.prime_three h3n (by norm_num) (by decide)
        (Erdos1052H1H1H2R1.mod_of_odd_quot hed (by decide) (by decide)) (by norm_num)
    have h28 : d = 28 → 41 ∣ n := fun hEq => by
      subst hEq
      exact Erdos1052H1H1H2R1.factor_dvd_n (d := 4) h Nat.prime_three h3n (by norm_num) (by decide)
        (Erdos1052H1H1H2R1.mod_of_odd_quot hed (by decide) (by decide)) (by norm_num)
    exact (h1 n h S hS h3S hcard2 h4d ⟨d, hg1, hed, h8, h12, h20, h28⟩ hsrc).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · have hm4 : n.factorization 3 % 4 = 2 := by
      have h2d : 2 * 2 ∣ 2 * d ∧ d % (2 * 2) = 2 :=
        (show ∀ x ∈ ([6, 10, 14, 22, 26, 34, 38] : List ℕ), 2 * 2 ∣ 2 * x ∧ x % (2 * 2) = 2 by decide) d hg2
      exact Erdos1052H1H1H2R1.mod_of_odd_quot hed h2d.1 h2d.2
    have h5n : 5 ∣ n := Erdos1052H1H1H2R1.factor_dvd_n (d := 2) h Nat.prime_three h3n
      (by norm_num) (by decide) hm4 (by norm_num)
    have h6 : d = 6 → 73 ∣ n := fun hEq => by
      subst hEq
      exact Erdos1052H1H1H2R1.factor_dvd_n (d := 6) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num)
    have h10 : d = 10 → 5 ∈ S ∧ 1181 ∣ n := fun hEq => by
      subst hEq
      exact ⟨(hS 5).mpr ⟨by norm_num, by decide,
          Erdos1052H1H1H2R1.sq_dvd_n (d := 10) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num)⟩,
        Erdos1052H1H1H2R1.factor_dvd_n (d := 10) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num)⟩
    have h14 : d = 14 → 29 ∣ n := fun hEq => by
      subst hEq
      exact Erdos1052H1H1H2R1.factor_dvd_n (d := 14) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num)
    have h22 : d = 22 → 5501 ∣ n ∧ ∀ q ∈ ([3, 5, 7, 13, 17, 19] : List ℕ), ¬ q ∣ n.factorization 3 := fun hEq => by
      subst hEq
      refine ⟨Erdos1052H1H1H2R1.factor_dvd_n (d := 22) h Nat.prime_three h3n (by norm_num) (by decide) hed Erdos1052H1H1H2R1.dvd_5501_22, ?_⟩
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Erdos1052H1H1H2R1.not_dvd_of_mod_mul (b := 22) hed (by decide) (hexcl 66 (by decide)) (by decide) (by decide)
      · exact Erdos1052H1H1H2R1.not_dvd_of_mod_mul (b := 22) hed (by decide) (hexcl 110 (by decide)) (by decide) (by decide)
      · exact Erdos1052H1H1H2R1.not_dvd_of_mod_mul (b := 22) hed (by decide) (hexcl 154 (by decide)) (by decide) (by decide)
      · exact Erdos1052H1H1H2R1.not_dvd_of_mod_mul (b := 22) hed (by decide) (hexcl 286 (by decide)) (by decide) (by decide)
      · exact Erdos1052H1H1H2R1.not_dvd_of_mod_mul (b := 22) hed (by decide) (hexcl 374 (by decide)) (by decide) (by decide)
      · exact Erdos1052H1H1H2R1.not_dvd_of_mod_mul (b := 22) hed (by decide) (hexcl 418 (by decide)) (by decide) (by decide)
    have h26 : d = 26 → 53 ∣ n := fun hEq => by
      subst hEq
      exact Erdos1052H1H1H2R1.factor_dvd_n (d := 26) h Nat.prime_three h3n (by norm_num) (by decide) hed Erdos1052H1H1H2R1.dvd_53_26
    exact (h2 n h S hS h3S hcard2 hm4 h5n ⟨d, hg2, hed, h6, h10, h14, h22, h26⟩ hsrc).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · have hm6 : n.factorization 3 % 6 = 3 := by
      have h3d : 2 * 3 ∣ 2 * d ∧ d % (2 * 3) = 3 :=
        (show ∀ x ∈ ([9, 15, 21, 33, 39] : List ℕ), 2 * 3 ∣ 2 * x ∧ x % (2 * 3) = 3 by decide) d hg3
      exact Erdos1052H1H1H2R1.mod_of_odd_quot hed h3d.1 h3d.2
    have h7n : 7 ∣ n := Erdos1052H1H1H2R1.factor_dvd_n (d := 3) h Nat.prime_three h3n
      (by norm_num) (by decide) hm6 (by norm_num)
    have h9 : d = 9 → 19 ∣ n ∧ 37 ∣ n := fun hEq => by
      subst hEq
      exact ⟨Erdos1052H1H1H2R1.factor_dvd_n (d := 9) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num),
        Erdos1052H1H1H2R1.factor_dvd_n (d := 9) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num)⟩
    have h15 : d = 15 → 31 ∣ n ∧ 61 ∣ n := fun hEq => by
      subst hEq
      exact ⟨Erdos1052H1H1H2R1.factor_dvd_n (d := 15) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num),
        Erdos1052H1H1H2R1.factor_dvd_n (d := 15) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num)⟩
    have h21 : d = 21 → 7 ∈ S ∧ 43 ∣ n ∧ 547 ∣ n := fun hEq => by
      subst hEq
      exact ⟨(hS 7).mpr ⟨by norm_num, by decide,
          Erdos1052H1H1H2R1.sq_dvd_n (d := 21) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num)⟩,
        Erdos1052H1H1H2R1.factor_dvd_n (d := 21) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num),
        Erdos1052H1H1H2R1.factor_dvd_n (d := 21) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num)⟩
    have h33 : d = 33 → 67 ∣ n ∧ 661 ∣ n := fun hEq => by
      subst hEq
      exact ⟨Erdos1052H1H1H2R1.factor_dvd_n (d := 33) h Nat.prime_three h3n (by norm_num) (by decide) hed Erdos1052H1H1H2R1.dvd_67_33,
        Erdos1052H1H1H2R1.factor_dvd_n (d := 33) h Nat.prime_three h3n (by norm_num) (by decide) hed Erdos1052H1H1H2R1.dvd_661_33⟩
    have h39 : d = 39 → 79 ∣ n ∧ 157 ∣ n := fun hEq => by
      subst hEq
      exact ⟨Erdos1052H1H1H2R1.factor_dvd_n (d := 39) h Nat.prime_three h3n (by norm_num) (by decide) hed Erdos1052H1H1H2R1.dvd_79_39,
        Erdos1052H1H1H2R1.factor_dvd_n (d := 39) h Nat.prime_three h3n (by norm_num) (by decide) hed Erdos1052H1H1H2R1.dvd_157_39⟩
    exact (h3 n h S hS h3S hcard2 hm6 h7n ⟨d, hg3, hed, h9, h15, h21, h33, h39⟩ hsrc).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have hmodd : n.factorization 3 % 2 = 1 := by
      have h1d : 2 * 1 ∣ 2 * d ∧ d % (2 * 1) = 1 :=
        (show ∀ x ∈ ([17, 23, 25, 29, 31, 35, 37] : List ℕ), 2 * 1 ∣ 2 * x ∧ x % (2 * 1) = 1 by decide) d hg4
      exact Erdos1052H1H1H2R1.mod_of_odd_quot hed h1d.1 h1d.2
    have h17 : d = 17 → 103 ∣ n ∧ 307 ∣ n ∧ 1021 ∣ n := fun hEq => by
      subst hEq
      exact ⟨Erdos1052H1H1H2R1.factor_dvd_n (d := 17) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num),
        Erdos1052H1H1H2R1.factor_dvd_n (d := 17) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num),
        Erdos1052H1H1H2R1.factor_dvd_n (d := 17) h Nat.prime_three h3n (by norm_num) (by decide) hed (by norm_num)⟩
    have h25 : d = 25 → 61 ∣ n ∧ 151 ∣ n := fun hEq => by
      subst hEq
      exact ⟨Erdos1052H1H1H2R1.factor_dvd_n (d := 5) h Nat.prime_three h3n (by norm_num) (by decide)
          (Erdos1052H1H1H2R1.mod_of_odd_quot hed (by decide) (by decide)) (by norm_num),
        Erdos1052H1H1H2R1.factor_dvd_n (d := 25) h Nat.prime_three h3n (by norm_num) (by decide) hed Erdos1052H1H1H2R1.dvd_151_25⟩
    have h29 : d = 29 → 523 ∣ n ∧ 6091 ∣ n := fun hEq => by
      subst hEq
      exact ⟨Erdos1052H1H1H2R1.factor_dvd_n (d := 29) h Nat.prime_three h3n (by norm_num) (by decide) hed Erdos1052H1H1H2R1.dvd_523_29,
        Erdos1052H1H1H2R1.factor_dvd_n (d := 29) h Nat.prime_three h3n (by norm_num) (by decide) hed Erdos1052H1H1H2R1.dvd_6091_29⟩
    have h31 : d = 31 → 6883 ∣ n := fun hEq => by
      subst hEq
      exact Erdos1052H1H1H2R1.factor_dvd_n (d := 31) h Nat.prime_three h3n (by norm_num) (by decide) hed Erdos1052H1H1H2R1.dvd_6883_31
    have h35 : d = 35 → 61 ∣ n ∧ 547 ∣ n ∧ ∀ q ∈ ([17, 23, 25, 29, 31, 37] : List ℕ), ¬ q ∣ n.factorization 3 := fun hEq => by
      subst hEq
      refine ⟨Erdos1052H1H1H2R1.factor_dvd_n (d := 5) h Nat.prime_three h3n (by norm_num) (by decide)
          (Erdos1052H1H1H2R1.mod_of_odd_quot hed (by decide) (by decide)) (by norm_num),
        Erdos1052H1H1H2R1.factor_dvd_n (d := 7) h Nat.prime_three h3n (by norm_num) (by decide)
          (Erdos1052H1H1H2R1.mod_of_odd_quot hed (by decide) (by decide)) (by norm_num), ?_⟩
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Erdos1052H1H1H2R1.odd_not_dvd_lcm hed (by decide) (by decide) (by decide) (hexcl 595 (by decide))
      · exact Erdos1052H1H1H2R1.odd_not_dvd_lcm hed (by decide) (by decide) (by decide) (hexcl 805 (by decide))
      · exact Erdos1052H1H1H2R1.odd_not_dvd_lcm hed (by decide) (by decide) (by decide) (hexcl 175 (by decide))
      · exact Erdos1052H1H1H2R1.odd_not_dvd_lcm hed (by decide) (by decide) (by decide) (hexcl 1015 (by decide))
      · exact Erdos1052H1H1H2R1.odd_not_dvd_lcm hed (by decide) (by decide) (by decide) (hexcl 1085 (by decide))
      · exact Erdos1052H1H1H2R1.odd_not_dvd_lcm hed (by decide) (by decide) (by decide) (hexcl 1295 (by decide))
    have h37 : d = 37 → 18427 ∣ n ∧ ∀ q ∈ ([17, 23, 25, 29, 31, 35] : List ℕ), ¬ q ∣ n.factorization 3 := fun hEq => by
      subst hEq
      refine ⟨Erdos1052H1H1H2R1.factor_dvd_n (d := 37) h Nat.prime_three h3n (by norm_num) (by decide) hed Erdos1052H1H1H2R1.dvd_18427_37, ?_⟩
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Erdos1052H1H1H2R1.odd_not_dvd_lcm hed (by decide) (by decide) (by decide) (hexcl 629 (by decide))
      · exact Erdos1052H1H1H2R1.odd_not_dvd_lcm hed (by decide) (by decide) (by decide) (hexcl 851 (by decide))
      · exact Erdos1052H1H1H2R1.odd_not_dvd_lcm hed (by decide) (by decide) (by decide) (hexcl 925 (by decide))
      · exact Erdos1052H1H1H2R1.odd_not_dvd_lcm hed (by decide) (by decide) (by decide) (hexcl 1073 (by decide))
      · exact Erdos1052H1H1H2R1.odd_not_dvd_lcm hed (by decide) (by decide) (by decide) (hexcl 1147 (by decide))
      · exact Erdos1052H1H1H2R1.odd_not_dvd_lcm hed (by decide) (by decide) (by decide) (hexcl 1295 (by decide))
    exact (h4 n h S hS h3S hcard2 hmodd ⟨d, hg4, hed, h17, h25, h29, h31, h35, h37⟩ hsrc).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
