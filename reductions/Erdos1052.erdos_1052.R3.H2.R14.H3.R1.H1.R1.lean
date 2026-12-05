import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1
import Mathlib

/-!
# Exact `v₂ = 1` Unitary-Cofactor Pairing & Simple/Repeated Top-Prime Split (`R3.H2.R14.H3.R1.H1.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1.H1` (largest prime `P ≥ 5` with `P % 4 = 1`,
`P ∣ 1 + r ^ v_r(n)` for an even-exponent repeated odd prime `r < P`) by proving unconditionally:

1. **Unitary-factor divisibility (`one_add_pow_dvd_two_mul`)**:
   for every `p ∈ n.primeFactors`, splitting unitary divisors along `p ^ v_p(n) ∥ n` yields
   `1 + p ^ n.factorization p ∣ 2 * n`.
2. **Simultaneous exact `v₂ = 1` odd cofactors on BOTH `r` and `P`**:
   - Because `r` is odd and `Even (v_r(n))`, `(1 + r ^ v_r(n)) % 4 = 2`, `(1 + r ^ v_r(n)).factorization 2 = 1`,
     and `(1 + r ^ v_r(n)) / 2` is an odd multiple of `P` dividing `n` and coprime to `r`.
   - Because `P % 4 = 1`, `(1 + P ^ v_P(n)) % 4 = 2` for EVERY exponent `v_P(n) ≥ 1`, forcing
     `(1 + P ^ v_P(n)).factorization 2 = 1` and making `(1 + P ^ v_P(n)) / 2` an odd `< P`-smooth
     divisor of `n` coprime to `P`.
3. **Top-exponent dichotomy (`n.factorization P = 1` vs `2 ≤ n.factorization P`)**:
   - `H1` (`n.factorization P = 1`): `3 ≤ (1 + P) / 2 ∣ n` and every prime `q ∣ (1 + P) / 2`
     belongs to `n.primeFactors` and satisfies `2 * q ≤ P + 1`.
   - `H2` (`2 ≤ n.factorization P`): `13 ≤ (1 + P ^ v_P(n)) / 2 ∣ n` and `25 ≤ P ^ v_P(n)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1

open Finset
open scoped BigOperators

/-- Simple top prime (`n.factorization P = 1`, `P % 4 = 1`): both `(1 + r ^ v_r(n)) / 2` (an odd
multiple of `P` coprime to `r`) and `(1 + P) / 2` (an odd `< P`-smooth divisor `≥ 3` coprime to `P`)
divide `n`, and `(1 + P) / 2` supplies an odd prime descendant `q` with `2 * q ≤ P + 1`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → P % 4 = 1 → (∀ q ∈ n.primeFactors, q ≤ P) →
    n.factorization P = 1 →
    r ∈ n.primeFactors → 3 ≤ r → r < P → 2 ≤ n.factorization r → Even (n.factorization r) →
    P ∣ (1 + r ^ n.factorization r) / 2 →
    ((1 + r ^ n.factorization r) / 2) % 2 = 1 →
    (1 + r ^ n.factorization r) / 2 ∣ n →
    Nat.Coprime r ((1 + r ^ n.factorization r) / 2) →
    3 ≤ (1 + P) / 2 → ((1 + P) / 2) % 2 = 1 → (1 + P) / 2 ∣ n → Nat.Coprime P ((1 + P) / 2) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ 2 * q ≤ P + 1 ∧ q ∣ (1 + P) / 2) →
    1 ≤ a → 2 ^ a + 1 ∣ n → a ≤ A₁

/-- Repeated top prime (`2 ≤ n.factorization P`, `P % 4 = 1`): both `(1 + r ^ v_r(n)) / 2` (an odd
multiple of `P` coprime to `r`) and `(1 + P ^ v_P(n)) / 2` (an odd `< P`-smooth divisor `≥ 13`
coprime to `P`) divide `n`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → P % 4 = 1 → (∀ q ∈ n.primeFactors, q ≤ P) →
    2 ≤ n.factorization P →
    r ∈ n.primeFactors → 3 ≤ r → r < P → 2 ≤ n.factorization r → Even (n.factorization r) →
    P ∣ (1 + r ^ n.factorization r) / 2 →
    ((1 + r ^ n.factorization r) / 2) % 2 = 1 →
    (1 + r ^ n.factorization r) / 2 ∣ n →
    Nat.Coprime r ((1 + r ^ n.factorization r) / 2) →
    13 ≤ (1 + P ^ n.factorization P) / 2 →
    ((1 + P ^ n.factorization P) / 2) % 2 = 1 →
    (1 + P ^ n.factorization P) / 2 ∣ n →
    Nat.Coprime P ((1 + P ^ n.factorization P) / 2) →
    (∀ q : ℕ, q.Prime → q ∣ (1 + P ^ n.factorization P) / 2 → q ∈ n.primeFactors ∧ q < P) →
    1 ≤ a → 2 ^ a + 1 ∣ n → a ≤ A₂

lemma one_add_pow_dvd_two_mul {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) :
    1 + p ^ n.factorization p ∣ 2 * n := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := hn.2.ne'
  set Q := p ^ n.factorization p
  have hQ_pos : 0 < Q := pow_pos hp_pr.pos _
  have hQ_dvd : Q ∣ n := Nat.ordProj_dvd n p
  set m := n / Q
  have hnm : n = Q * m := (Nat.mul_div_cancel' hQ_dvd).symm
  have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hnm; exact hn0 hnm
  have hcop : Nat.Coprime Q m := by
    have hnd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp_pr hn0
    exact (hp_pr.coprime_iff_not_dvd.mpr hnd).pow_left _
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
  have hU_eq : U = Um ∪ Um.image (fun u => Q * u) := by
    ext d
    simp only [U, Um, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hcd⟩
      by_cases hpd : p ∣ d
      · right
        have hnd_nd : ¬ p ∣ n / d := fun h =>
          hp_pr.not_dvd_one (hcd.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
        have hQ_dvd_d : Q ∣ d := by
          have hd0 : d ≠ 0 := fun h => hn0 (by rw [h, zero_dvd_iff] at hdn; exact hdn)
          have hnd0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn.2 hdn) (Nat.pos_of_ne_zero hd0)).ne'
          have hfac : n.factorization p = d.factorization p := by
            conv_lhs => rw [← Nat.mul_div_cancel' hdn]
            rw [Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hnd_nd, add_zero]
          exact (hp_pr.pow_dvd_iff_le_factorization hd0).mpr (by omega)
        obtain ⟨u, rfl⟩ := hQ_dvd_d
        have hum : u ∣ m := (mul_dvd_mul_iff_left hQ_pos.ne').mp (hnm ▸ hdn)
        have hdiv_eq : Q * m / (Q * u) = m / u := Nat.mul_div_mul_left m u hQ_pos
        rw [hnm, hdiv_eq] at hcd
        exact ⟨u, ⟨⟨hum, hm0⟩, (Nat.coprime_mul_iff_left.mp hcd).2⟩, rfl⟩
      · left
        have hcopQd : Nat.Coprime Q d := (hp_pr.coprime_iff_not_dvd.mpr hpd).pow_left _
        have hdm : d ∣ m := hcopQd.symm.dvd_of_dvd_mul_left (hnm ▸ hdn)
        have hdiv_eq : n / d = Q * (m / d) := by rw [hnm, Nat.mul_div_assoc Q hdm]
        rw [hdiv_eq] at hcd
        exact ⟨⟨hdm, hm0⟩, (Nat.coprime_mul_iff_right.mp hcd).2⟩
    · rintro (⟨⟨hdm, _⟩, hcu⟩ | ⟨u, ⟨⟨hum, _⟩, hcu⟩, rfl⟩)
      · have hdn : d ∣ n := hdm.trans ⟨Q, by rw [hnm, mul_comm]⟩
        have hdiv_eq : n / d = Q * (m / d) := by rw [hnm, Nat.mul_div_assoc Q hdm]
        have hcop_dQ : Nat.Coprime d Q := (hcop.coprime_dvd_right hdm).symm
        exact ⟨⟨hdn, hn0⟩, by rw [hdiv_eq]; exact hcop_dQ.mul_right hcu⟩
      · have hdn : Q * u ∣ n := hnm ▸ mul_dvd_mul_left Q hum
        have hdiv_eq : n / (Q * u) = m / u := by rw [hnm, Nat.mul_div_mul_left m u hQ_pos]
        have hcop_Qm : Nat.Coprime Q (m / u) := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hum)
        exact ⟨⟨hdn, hn0⟩, by rw [hdiv_eq]; exact hcop_Qm.mul_left hcu⟩
  have hdisj : Disjoint Um (Um.image (fun u => Q * u)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨hdm, _⟩ := Finset.mem_filter.mp hd1
    have hdm' : d ∣ m := (Nat.mem_divisors.mp hdm).1
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hd2
    have hp_ge1 : 1 ≤ n.factorization p :=
      hp_pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hp_dvd_Q : p ∣ Q := dvd_pow_self p (by omega)
    have hp_dvd_m : p ∣ m := (hp_dvd_Q.trans (dvd_mul_right Q u)).trans hdm'
    exact hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_Q hp_dvd_m)
  have hsum_split : ∑ d ∈ U, d = (1 + Q) * ∑ u ∈ Um, u := by
    rw [hU_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hQ_pos h),
      ← Finset.mul_sum]
    ring
  exact ⟨∑ u ∈ Um, u, by rw [← hsum_U, hsum_split]⟩

lemma odd_half_of_mod4_eq_two {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hmod : (1 + p ^ n.factorization p) % 4 = 2) :
    ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
    (1 + p ^ n.factorization p) / 2 ∣ n ∧
    Nat.Coprime p ((1 + p ^ n.factorization p) / 2) := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hd_2n := one_add_pow_dvd_two_mul hn hp
  have h2eq : 2 * ((1 + p ^ n.factorization p) / 2) = 1 + p ^ n.factorization p := by omega
  have hhalf_dvd : (1 + p ^ n.factorization p) / 2 ∣ n := by
    rw [← h2eq] at hd_2n
    exact (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hd_2n
  have hcop : Nat.Coprime p ((1 + p ^ n.factorization p) / 2) := by
    refine hp_pr.coprime_iff_not_dvd.mpr fun hpd => ?_
    have hpd_sum : p ∣ 1 + p ^ n.factorization p := hpd.trans ⟨2, by omega⟩
    have hv_pos : 1 ≤ n.factorization p :=
      hp_pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hpd_pow : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    exact hp_pr.not_dvd_one ((Nat.dvd_add_left hpd_pow).mp hpd_sum)
  exact ⟨by omega, hhalf_dvd, hcop⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1.H1 := by
  rintro ⟨A₁, h1⟩ ⟨A₂, h2⟩
  refine ⟨max A₁ A₂, fun n P r hn hP hP5 hmax hr hr3 hr_lt hre hrev hPr hP4 _h2P ha1 hseed _hnotm hsmooth _hdesc => ?_⟩
  have hP_pr : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_mod4 : (1 + r ^ n.factorization r) % 4 = 2 := by
    obtain ⟨m, hm⟩ := hrev
    have hr_odd : Odd r := hr_pr.odd_of_ne_two (by omega)
    obtain ⟨t, ht⟩ := hr_odd
    have hsq : ((2 * t + 1) ^ 2) % 4 = 1 := by
      have : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
      omega
    have hpow : (r ^ (m + m)) % 4 = 1 := by
      rw [← two_mul, pow_mul, ht, Nat.pow_mod, hsq, one_pow]; decide
    rw [hm, Nat.add_mod, hpow]
  obtain ⟨hr_half_odd, hr_half_dvd, hr_half_cop⟩ := odd_half_of_mod4_eq_two hn hr hr_mod4
  have hP_dvd_rhalf : P ∣ (1 + r ^ n.factorization r) / 2 := by
    have h2eq : 2 * ((1 + r ^ n.factorization r) / 2) = 1 + r ^ n.factorization r := by omega
    rw [← h2eq] at hPr
    exact (hP_pr.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by decide) hd; omega).dvd_of_dvd_mul_left hPr
  have hP_mod4 : (1 + P ^ n.factorization P) % 4 = 2 := by
    have hpow : (P ^ n.factorization P) % 4 = 1 := by
      rw [Nat.pow_mod, hP4, one_pow]; decide
    rw [Nat.add_mod, hpow]
  obtain ⟨hP_half_odd, hP_half_dvd, hP_half_cop⟩ := odd_half_of_mod4_eq_two hn hP hP_mod4
  have hvP_pos : 1 ≤ n.factorization P :=
    hP_pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hP)
  by_cases hvP1 : n.factorization P = 1
  · rw [hvP1, pow_one] at hP_half_odd hP_half_dvd hP_half_cop
    have hge3 : 3 ≤ (1 + P) / 2 := by omega
    have hne1 : (1 + P) / 2 ≠ 1 := by omega
    obtain ⟨q, hq_pr, hq_dvd_half⟩ := Nat.exists_prime_and_dvd hne1
    have hq_ne2 : q ≠ 2 := by rintro rfl; omega
    have hq_ge3 : 3 ≤ q := by have := hq_pr.two_le; omega
    have hq_dvd_1P : q ∣ 1 + P ^ n.factorization P := by
      rw [hvP1, pow_one]
      exact hq_dvd_half.trans ⟨2, by omega⟩
    have hq_mem : q ∈ n.primeFactors := (hsmooth q hq_pr hq_dvd_1P).1
    have h2q : 2 * q ≤ P + 1 := by
      have hle := Nat.le_of_dvd (by omega) hq_dvd_half
      omega
    exact (h1 n P r hn hP hP5 hP4 hmax hvP1 hr hr3 hr_lt hre hrev hP_dvd_rhalf hr_half_odd
      hr_half_dvd hr_half_cop hge3 hP_half_odd hP_half_dvd hP_half_cop
      ⟨q, hq_mem, hq_ge3, h2q, hq_dvd_half⟩ ha1 hseed).trans (le_max_left _ _)
  · have hvP2 : 2 ≤ n.factorization P := by omega
    have hP25 : 25 ≤ P ^ n.factorization P := by
      calc 25 = 5 ^ 2 := by decide
        _ ≤ P ^ 2 := Nat.pow_le_pow_left hP5 2
        _ ≤ P ^ n.factorization P := Nat.pow_le_pow_right (by omega) hvP2
    have hge13 : 13 ≤ (1 + P ^ n.factorization P) / 2 := by omega
    have hsmooth_half : ∀ q : ℕ, q.Prime → q ∣ (1 + P ^ n.factorization P) / 2 →
        q ∈ n.primeFactors ∧ q < P := fun q hq hqd =>
      hsmooth q hq (hqd.trans ⟨2, by omega⟩)
    exact (h2 n P r hn hP hP5 hP4 hmax hvP2 hr hr3 hr_lt hre hrev hP_dvd_rhalf hr_half_odd
      hr_half_dvd hr_half_cop hge13 hP_half_odd hP_half_dvd hP_half_cop hsmooth_half ha1 hseed).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R1
