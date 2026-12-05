import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1
import Mathlib

/-!
# Quadratic Reciprocity `P % 8 = 3` Odd-`a` Forcing & Exact Cofactor Split (`R3.H2.R14.H2.R1.H1.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1.H1` (simple largest prime factor `P ≥ 5` with
`P ∣ 2 ^ a + 1`, `P % 8 ≠ 7`, `1 + P ≠ 2 ^ c`) by splitting along `P % 4 = 1` (`H1`) versus
`P % 8 = 3` (`H2`) and proving unconditionally:

1. **Case `P % 4 = 1` (`H1`)**:
   `(1 + P) % 4 = 2` fixes `(1 + P).factorization 2 = 1`, so `(1 + P) / 2` is an odd divisor of `n`
   at least `3` and coprime to `P`, with all prime factors strictly below `P`.
2. **Case `P % 8 = 3` (`H2`)**:
   - **Quadratic reciprocity odd-`a` forcing (`odd_a_of_mod8_eq_three`)**: if `Even a` (`a = 2 * m`),
     then `((2 : ZMod P) ^ m) ^ 2 = -1`, contradicting `ZMod.exists_sq_eq_neg_one_iff` for `P % 4 = 3`.
     Hence `Odd a`, forcing `3 ≤ a` and `3 ∣ 2 ^ a + 1 ∣ n` (`3 ∈ n.primeFactors`).
   - **Exact 2-adic valuation `2` & sharpened quarter-descendant**: `5 ≤ P` and `P % 8 = 3` force
     `11 ≤ P`, `(1 + P) % 8 = 4`, `(1 + P).factorization 2 = 2`, and `3 ≤ (1 + P) / 4` odd dividing
     `n` (coprime to `P`), supplying an odd prime descendant `q ∈ n.primeFactors` with `4 * q ≤ P + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1

open Finset
open scoped BigOperators

/-- Regime `P % 4 = 1`: exact 2-adic valuation `(1 + P).factorization 2 = 1`, odd cofactor
`3 ≤ (1 + P) / 2 ∣ n` coprime to `P`, and `< P`-smoothness of `1 + P`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → P % 4 = 1 → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 → P ∣ 2 ^ a + 1 → 2 ≤ a → 2 ^ a + 1 ∣ n →
    (1 + P).factorization 2 = 1 →
    3 ≤ (1 + P) / 2 → ((1 + P) / 2) % 2 = 1 → (1 + P) / 2 ∣ n → Nat.Coprime P ((1 + P) / 2) →
    (∀ q : ℕ, q.Prime → q ∣ 1 + P → q ∈ n.primeFactors ∧ q < P) →
    a ≤ A₁

/-- Regime `P % 8 = 3`: quadratic reciprocity forces `Odd a`, `3 ≤ a`, `3 ∈ n.primeFactors`,
`11 ≤ P`, `(1 + P).factorization 2 = 2`, odd quarter-cofactor `3 ≤ (1 + P) / 4 ∣ n`, and an odd
prime descendant `q ∈ n.primeFactors` with `4 * q ≤ P + 1`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 11 ≤ P → P % 8 = 3 → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 → P ∣ 2 ^ a + 1 → 3 ≤ a → Odd a → 2 ^ a + 1 ∣ n →
    3 ∈ n.primeFactors →
    (1 + P).factorization 2 = 2 →
    3 ≤ (1 + P) / 4 → ((1 + P) / 4) % 2 = 1 → (1 + P) / 4 ∣ n → Nat.Coprime P ((1 + P) / 4) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ 4 * q ≤ P + 1 ∧ q ∣ 1 + P) →
    a ≤ A₂

lemma one_add_P_dvd_two_mul {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hP : P ∈ n.primeFactors) (hvP : n.factorization P = 1) :
    1 + P ∣ 2 * n := by
  have hP_pr : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hP_dvd : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  have hn0 : n ≠ 0 := hn.2.ne'
  set m := n / P
  have hnm : n = P * m := (Nat.mul_div_cancel' hP_dvd).symm
  have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hnm; exact hn0 hnm
  have hcop : Nat.Coprime P m := by
    refine hP_pr.coprime_iff_not_dvd.mpr fun hPm => ?_
    have hP2 : P ^ 2 ∣ n := by
      obtain ⟨k, hk⟩ := hPm
      exact ⟨k, by rw [hnm, hk]; ring⟩
    have hle := (hP_pr.pow_dvd_iff_le_factorization hn0).mp hP2
    omega
  set U := n.divisors.filter (fun d => Nat.Coprime d (n / d))
  set Um := m.divisors.filter (fun u => Nat.Coprime u (m / u))
  have hsum_U : ∑ d ∈ U, d = 2 * n := by
    have hmem_n : n ∈ U := by
      simp only [U, Finset.mem_filter, Nat.mem_divisors, Nat.div_self hn.2]
      exact ⟨⟨dvd_rfl, hn0⟩, Nat.coprime_one_right n⟩
    have hprop : Erdos1052.properUnitaryDivisors n = U.erase n := by
      ext d
      simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hlt⟩, hd, hc⟩; exact ⟨hlt.ne, ⟨hd, hn0⟩, hc⟩
      · rintro ⟨hne, ⟨hd, _⟩, hc⟩
        have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => hn0 (by rw [h, zero_dvd_iff] at hd; exact hd)
        exact ⟨⟨hd0, lt_of_le_of_ne (Nat.le_of_dvd hn.2 hd) hne⟩, hd, hc⟩
    have h1 := Finset.add_sum_erase U (fun d => d) hmem_n
    rw [← hprop, hn.1] at h1
    omega
  have hU_eq : U = Um ∪ Um.image (fun u => P * u) := by
    ext d
    simp only [U, Um, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hcd⟩
      by_cases hPd : P ∣ d
      · right
        obtain ⟨u, rfl⟩ := hPd
        have hum : u ∣ m := (mul_dvd_mul_iff_left hP_pr.ne_zero).mp (hnm ▸ hdn)
        have hdiv_eq : P * m / (P * u) = m / u := Nat.mul_div_mul_left m u hP_pr.pos
        rw [hnm, hdiv_eq] at hcd
        exact ⟨u, ⟨⟨hum, hm0⟩, (Nat.coprime_mul_iff_left.mp hcd).2⟩, rfl⟩
      · left
        have hcopPd : Nat.Coprime P d := hP_pr.coprime_iff_not_dvd.mpr hPd
        have hdm : d ∣ m := hcopPd.symm.dvd_of_dvd_mul_left (hnm ▸ hdn)
        have hdiv_eq : n / d = P * (m / d) := by
          rw [hnm, Nat.mul_div_assoc P hdm]
        rw [hdiv_eq] at hcd
        exact ⟨⟨hdm, hm0⟩, (Nat.coprime_mul_iff_right.mp hcd).2⟩
    · rintro (⟨⟨hdm, _⟩, hcu⟩ | ⟨u, ⟨⟨hum, _⟩, hcu⟩, rfl⟩)
      · have hdn : d ∣ n := hdm.trans ⟨P, by rw [hnm, mul_comm]⟩
        have hdiv_eq : n / d = P * (m / d) := by rw [hnm, Nat.mul_div_assoc P hdm]
        have hcop_dP : Nat.Coprime d P := (hcop.coprime_dvd_right hdm).symm
        exact ⟨⟨hdn, hn0⟩, by rw [hdiv_eq]; exact hcop_dP.mul_right hcu⟩
      · have hdn : P * u ∣ n := hnm ▸ mul_dvd_mul_left P hum
        have hdiv_eq : n / (P * u) = m / u := by rw [hnm, Nat.mul_div_mul_left m u hP_pr.pos]
        have hcop_Pm : Nat.Coprime P (m / u) := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hum)
        exact ⟨⟨hdn, hn0⟩, by rw [hdiv_eq]; exact hcop_Pm.mul_left hcu⟩
  have hdisj : Disjoint Um (Um.image (fun u => P * u)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨hdm, _⟩ := Finset.mem_filter.mp hd1
    have hdm' : d ∣ m := (Nat.mem_divisors.mp hdm).1
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd2
    exact hP_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl ((dvd_mul_right P u).trans hdm'))
  have hsum_split : ∑ d ∈ U, d = (1 + P) * ∑ u ∈ Um, u := by
    rw [hU_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hP_pr.pos h),
      ← Finset.mul_sum]
    ring
  exact ⟨∑ u ∈ Um, u, by rw [← hsum_U, hsum_split]⟩

lemma odd_a_of_mod8_eq_three {P a : ℕ} (hP : P.Prime) (hmod : P % 8 = 3)
    (hdvd : P ∣ 2 ^ a + 1) :
    Odd a := by
  by_contra hnotOdd
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnotOdd
  haveI : Fact P.Prime := ⟨hP⟩
  have hzero : ((2 ^ a + 1 : ℕ) : ZMod P) = 0 :=
    (ZMod.natCast_eq_zero_iff (2 ^ a + 1) P).mpr hdvd
  have hsq : ((2 : ZMod P) ^ m) ^ 2 = -1 := by
    have hpow : ((2 : ZMod P) ^ m) ^ 2 + 1 = 0 := by
      calc ((2 : ZMod P) ^ m) ^ 2 + 1
          = (2 : ZMod P) ^ (m + m) + 1 := by rw [sq, ← pow_add]
        _ = (2 : ZMod P) ^ a + 1 := by rw [← hm]
        _ = ((2 ^ a + 1 : ℕ) : ZMod P) := by push_cast; rfl
        _ = 0 := hzero
    exact eq_neg_of_add_eq_zero_left hpow
  have hex : IsSquare (-1 : ZMod P) := ⟨(2 : ZMod P) ^ m, by rw [← sq, hsq]⟩
  have hne3 : P % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := P)).mp (by
    obtain ⟨x, hx⟩ := hex; exact ⟨x, by simpa [sq] using hx⟩)
  omega

lemma val2_of_mod4_eq_two {m : ℕ} (hm : m % 4 = 2) : m.factorization 2 = 1 := by
  have hd2 : 2 ∣ m := by omega
  have hnd4 : ¬ 2 ^ 2 ∣ m := by omega
  have hge1 : 1 ≤ m.factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by omega) hd2
  have hlt2 : ¬ 2 ≤ m.factorization 2 := fun h2 =>
    hnd4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h2)
  omega

lemma val2_of_mod8_eq_four {m : ℕ} (hm : m % 8 = 4) : m.factorization 2 = 2 := by
  have hd4 : 2 ^ 2 ∣ m := by omega
  have hnd8 : ¬ 2 ^ 3 ∣ m := by omega
  have hge2 : 2 ≤ m.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd4
  have hlt3 : ¬ 3 ≤ m.factorization 2 := fun h3 =>
    hnd8 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h3)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1.H1 := by
  rintro ⟨A₁, h1⟩ ⟨A₂, h2⟩
  refine ⟨max A₁ A₂, fun n P hn hP hP5 hmax hvP hPseed ha2 hseed hmod8 _hno _hnotm hsmooth _hdesc => ?_⟩
  have hP_pr : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hP_odd : Odd P := hP_pr.odd_of_ne_two (by omega)
  have h1P_dvd : 1 + P ∣ 2 * n := one_add_P_dvd_two_mul hn hP hvP
  obtain ⟨t, ht⟩ := hP_odd
  by_cases hP4 : P % 4 = 1
  · have hm4 : (1 + P) % 4 = 2 := by omega
    have hv2 : (1 + P).factorization 2 = 1 := val2_of_mod4_eq_two hm4
    have hhalf_ge3 : 3 ≤ (1 + P) / 2 := by omega
    have hhalf_odd : ((1 + P) / 2) % 2 = 1 := by omega
    have hhalf_dvd : (1 + P) / 2 ∣ n := by
      have h2eq : 2 * ((1 + P) / 2) = 1 + P := by omega
      rw [← h2eq] at h1P_dvd
      exact (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp h1P_dvd
    have hcop : Nat.Coprime P ((1 + P) / 2) := by
      refine hP_pr.coprime_iff_not_dvd.mpr fun hd => ?_
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    exact (h1 n P hn hP hP5 hP4 hmax hvP hPseed ha2 hseed hv2 hhalf_ge3 hhalf_odd hhalf_dvd hcop hsmooth).trans
      (le_max_left _ _)
  · have hP8 : P % 8 = 3 := by omega
    have hP11 : 11 ≤ P := by omega
    have ha_odd : Odd (padicValNat 2 n) := odd_a_of_mod8_eq_three hP_pr hP8 hPseed
    have ha3 : 3 ≤ padicValNat 2 n := by obtain ⟨k, hk⟩ := ha_odd; omega
    have h3_dvd_seed : 3 ∣ 2 ^ padicValNat 2 n + 1 := by
      have hd := Odd.nat_add_dvd_pow_add_pow 2 1 ha_odd
      simpa [one_pow] using hd
    have h3_mem : 3 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd_seed.trans hseed, hn.2.ne'⟩
    have hm8 : (1 + P) % 8 = 4 := by omega
    have hv2 : (1 + P).factorization 2 = 2 := val2_of_mod8_eq_four hm8
    have hq_ge3 : 3 ≤ (1 + P) / 4 := by omega
    have hq_odd : ((1 + P) / 4) % 2 = 1 := by omega
    have hq_dvd : (1 + P) / 4 ∣ n := by
      have h4eq : 2 * (2 * ((1 + P) / 4)) = 1 + P := by omega
      rw [← h4eq] at h1P_dvd
      have hd2 := (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp h1P_dvd
      exact (dvd_mul_left _ 2).trans hd2
    have hcop : Nat.Coprime P ((1 + P) / 4) := by
      refine hP_pr.coprime_iff_not_dvd.mpr fun hd => ?_
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    have hq_ne1 : (1 + P) / 4 ≠ 1 := by omega
    obtain ⟨q, hq_pr, hq_dvd_q⟩ := Nat.exists_prime_and_dvd hq_ne1
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      omega
    have hq_ge3' : 3 ≤ q := by have := hq_pr.two_le; omega
    have hq_dvd_1P : q ∣ 1 + P := hq_dvd_q.trans ⟨4, by omega⟩
    have hq_mem : q ∈ n.primeFactors := (hsmooth q hq_pr hq_dvd_1P).1
    have h4q : 4 * q ≤ P + 1 := by
      have hle := Nat.le_of_dvd (by omega) hq_dvd_q
      omega
    exact (h2 n P hn hP hP11 hP8 hmax hvP hPseed ha3 ha_odd hseed h3_mem hv2 hq_ge3 hq_odd
      hq_dvd hcop ⟨q, hq_mem, hq_ge3', h4q, hq_dvd_1P⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R1_H1_R1
