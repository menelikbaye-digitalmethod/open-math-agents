import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R5
import Mathlib

/-!
# Fixed-Prime Unitary Cofactor Trichotomy: Simple `2 (mod 3)` `3`-Forcing, Even-Power Half-Cofactor, and Odd-Power Algebraic Quotient (`R3.H2.R5.H2.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R3_H2_R5.H2` (bounding `padicValNat 2 n` when a fixed prime
`p ≥ 5` divides `n` with `2 ≤ n.factorization p ∨ p % 3 = 2`) by proving unconditionally
`1 + p ^ n.factorization p ∣ 2 * n` and splitting cleanly into three arithmetic regimes:

1. **Simple `2 (mod 3)` regime (`H1`: `n.factorization p = 1`, `p % 3 = 2`)**:
   `3 ∣ 1 + p ∣ 2 * n` unconditionally forces `3 ∈ n.primeFactors` (`3 ∣ n`) and `(1 + p) / 2 ∣ n`
   with `3 ∣ (1 + p) / 2` and `3 ≤ (1 + p) / 2`.
2. **Repeated even-exponent regime (`H2`: `2 ≤ n.factorization p`, `Even (n.factorization p)`)**:
   `(1 + p ^ v_p(n)) % 4 = 2` forces `(1 + p ^ v_p(n)).factorization 2 = 1`, making
   `(1 + p ^ v_p(n)) / 2` an odd divisor of `n` at least `13` and coprime to `p`.
3. **Repeated odd-exponent regime (`H3`: `3 ≤ n.factorization p`, `Odd (n.factorization p)`)**:
   algebraic factorization `1 + p ∣ 1 + p ^ v_p(n)` supplies an odd cofactor
   `q = (1 + p ^ v_p(n)) / (1 + p)` dividing `n` with `21 ≤ q` and `Nat.Coprime p q`, while
   `p % 4 = 3 → 4 ∣ 1 + p ^ v_p(n)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1

open Finset
open scoped BigOperators

/-- Simple `2 (mod 3)` regime (`n.factorization p = 1`, `p % 3 = 2`): forces `3 ∈ n.primeFactors`
and `3 ∣ (1 + p) / 2 ∣ n` with `3 ≤ (1 + p) / 2` and `Nat.Coprime p ((1 + p) / 2)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p % 3 = 2 →
    ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      p ∈ n.primeFactors → n.factorization p = 1 →
      3 ∈ n.primeFactors → 3 ≤ (1 + p) / 2 → 3 ∣ (1 + p) / 2 →
      (1 + p) / 2 ∣ n → Nat.Coprime p ((1 + p) / 2) →
      padicValNat 2 n ≤ A₁

/-- Repeated even-exponent regime (`2 ≤ v_p(n)`, `Even v_p(n)`): exact `v₂(1 + p ^ v_p(n)) = 1`,
injecting the odd unitary cofactor `13 ≤ (1 + p ^ v_p(n)) / 2 ∣ n` coprime to `p`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      p ∈ n.primeFactors → 2 ≤ n.factorization p → Even (n.factorization p) →
      (1 + p ^ n.factorization p).factorization 2 = 1 →
      13 ≤ (1 + p ^ n.factorization p) / 2 →
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 →
      (1 + p ^ n.factorization p) / 2 ∣ n →
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2) →
      padicValNat 2 n ≤ A₂

/-- Repeated odd-exponent regime (`3 ≤ v_p(n)`, `Odd v_p(n)`): algebraic shift factorization
`1 + p ∣ 1 + p ^ v_p(n)` yields an odd quotient `q = (1 + p ^ v_p(n)) / (1 + p) ≥ 21` dividing `n`
and coprime to `p`, with `p % 4 = 3 → 4 ∣ 1 + p ^ v_p(n)`. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      p ∈ n.primeFactors → 3 ≤ n.factorization p → Odd (n.factorization p) →
      1 + p ∣ 1 + p ^ n.factorization p →
      21 ≤ (1 + p ^ n.factorization p) / (1 + p) →
      ((1 + p ^ n.factorization p) / (1 + p)) % 2 = 1 →
      (1 + p ^ n.factorization p) / (1 + p) ∣ n →
      Nat.Coprime p ((1 + p ^ n.factorization p) / (1 + p)) →
      (p % 4 = 3 → 4 ∣ 1 + p ^ n.factorization p) →
      padicValNat 2 n ≤ A₃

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
  have hcop : Nat.Coprime Q m :=
    (hp_pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp_pr hn0)).pow_left _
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

lemma odd_shift_quotient {p e : ℕ} (hp5 : 5 ≤ p) (hp_odd : Odd p) (he3 : 3 ≤ e) (he_odd : Odd e) :
    1 + p ∣ 1 + p ^ e ∧ 21 ≤ (1 + p ^ e) / (1 + p) ∧ ((1 + p ^ e) / (1 + p)) % 2 = 1 := by
  have hdvd : 1 + p ∣ 1 + p ^ e := by
    have h := Odd.nat_add_dvd_pow_add_pow p 1 he_odd
    simpa [add_comm, one_pow] using h
  have h21 : 21 ≤ (1 + p ^ e) / (1 + p) := by
    have hpow : p ^ 3 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he3
    have hident : (1 + p) * (p ^ 2 - p + 1) = 1 + p ^ 3 := by
      have hle : p ≤ p ^ 2 := by nlinarith
      zify [hle]; ring
    have hge21 : 21 ≤ p ^ 2 - p + 1 := by
      have hle : p ≤ p ^ 2 := by nlinarith
      zify [hle]; nlinarith
    have hmul_le : 21 * (1 + p) ≤ 1 + p ^ e := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le
  have hodd_q : ((1 + p ^ e) / (1 + p)) % 2 = 1 := by
    obtain ⟨k, rfl⟩ := he_odd
    have hfactor : ∀ j : ℕ, ∃ q : ℕ, 1 + p ^ (2 * j + 1) = (1 + p) * q ∧ q % 2 = 1 := by
      intro j
      induction j with
      | zero => exact ⟨1, by ring, by decide⟩
      | succ j ih =>
        obtain ⟨q, hq_eq, hq_mod⟩ := ih
        refine ⟨q + p ^ (2 * j + 1) * (p - 1), ?_, ?_⟩
        · have hstep : (1 + p) * (p - 1) + 1 = p ^ 2 := by zify [show 1 ≤ p by omega]; ring
          calc 1 + p ^ (2 * (j + 1) + 1)
              = 1 + p ^ (2 * j + 1) * p ^ 2 := by ring
            _ = 1 + p ^ (2 * j + 1) * ((1 + p) * (p - 1) + 1) := by rw [← hstep]
            _ = (1 + p ^ (2 * j + 1)) + (1 + p) * (p ^ (2 * j + 1) * (p - 1)) := by ring
            _ = (1 + p) * q + (1 + p) * (p ^ (2 * j + 1) * (p - 1)) := by rw [hq_eq]
            _ = (1 + p) * (q + p ^ (2 * j + 1) * (p - 1)) := by ring
        · obtain ⟨t, ht⟩ := hp_odd
          have hev_pm1 : 2 ∣ p - 1 := ⟨t, by omega⟩
          have hev_term : (p ^ (2 * j + 1) * (p - 1)) % 2 = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hev_pm1 _)
          rw [Nat.add_mod, hq_mod, hev_term]
    obtain ⟨q, hq_eq, hq_mod⟩ := hfactor k
    have hq_div : (1 + p ^ (2 * k + 1)) / (1 + p) = q := by
      rw [hq_eq, Nat.mul_div_right q (by omega)]
    rw [hq_div]; exact hq_mod
  exact ⟨hdvd, h21, hodd_q⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R5.H2 := by
  intro h1 h2 h3 p hp hp5
  obtain ⟨A₂, hA₂⟩ := h2 p hp hp5
  obtain ⟨A₃, hA₃⟩ := h3 p hp hp5
  classical
  let A₁ : ℕ := if hm3 : p % 3 = 2 then (h1 p hp hp5 hm3).choose else 0
  have hA₁ : p % 3 = 2 → ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      p ∈ n.primeFactors → n.factorization p = 1 →
      3 ∈ n.primeFactors → 3 ≤ (1 + p) / 2 → 3 ∣ (1 + p) / 2 →
      (1 + p) / 2 ∣ n → Nat.Coprime p ((1 + p) / 2) → padicValNat 2 n ≤ A₁ := by
    intro hm3
    simpa [A₁, dif_pos hm3] using (h1 p hp hp5 hm3).choose_spec
  refine ⟨max A₁ (max A₂ A₃), fun n hn hp_mem hcond => ?_⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hd_2n : 1 + p ^ n.factorization p ∣ 2 * n := one_add_pow_dvd_two_mul hn hp_mem
  have hv_pos : 1 ≤ n.factorization p :=
    hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
  by_cases hv1 : n.factorization p = 1
  · have hm3 : p % 3 = 2 := hcond.resolve_left (by omega)
    rw [hv1, pow_one] at hd_2n
    obtain ⟨t, ht⟩ := hp_odd
    have h2eq : 2 * ((1 + p) / 2) = 1 + p := by omega
    have hhalf_dvd : (1 + p) / 2 ∣ n := by
      rw [← h2eq] at hd_2n
      exact (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hd_2n
    have h3_half : 3 ∣ (1 + p) / 2 := by omega
    have h3_mem : 3 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_half.trans hhalf_dvd, hn.2.ne'⟩
    have hcop : Nat.Coprime p ((1 + p) / 2) := hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    exact (hA₁ hm3 n hn hp_mem hv1 h3_mem (by omega) h3_half hhalf_dvd hcop).trans (le_max_left _ _)
  · have hv2 : 2 ≤ n.factorization p := by omega
    rcases Nat.even_or_odd (n.factorization p) with hev | hodd
    · obtain ⟨m, hm⟩ := hev
      obtain ⟨t, ht⟩ := hp_odd
      have hsq : ((2 * t + 1) ^ 2) % 4 = 1 := by
        have : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
        omega
      have hpow4 : p ^ n.factorization p % 4 = 1 := by
        rw [hm, ← two_mul, pow_mul, ht, Nat.pow_mod, hsq, one_pow]; decide
      have hm4 : (1 + p ^ n.factorization p) % 4 = 2 := by rw [Nat.add_mod, hpow4]
      have hv2_eq1 : (1 + p ^ n.factorization p).factorization 2 = 1 := by
        have hd2 : 2 ∣ 1 + p ^ n.factorization p := by omega
        have hnd4 : ¬ 2 ^ 2 ∣ 1 + p ^ n.factorization p := by omega
        have hge1 := Nat.prime_two.factorization_pos_of_dvd (by positivity) hd2
        have hlt2 : ¬ 2 ≤ (1 + p ^ n.factorization p).factorization 2 := fun h2' =>
          hnd4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr h2')
        omega
      have hpow25 : 25 ≤ p ^ n.factorization p := by
        calc 25 = 5 ^ 2 := by decide
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (by omega) hv2
      have h2eq : 2 * ((1 + p ^ n.factorization p) / 2) = 1 + p ^ n.factorization p := by omega
      have hhalf_dvd : (1 + p ^ n.factorization p) / 2 ∣ n := by
        rw [← h2eq] at hd_2n
        exact (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hd_2n
      have hcop : Nat.Coprime p ((1 + p ^ n.factorization p) / 2) := hp.coprime_iff_not_dvd.mpr fun hd => by
        have hd_sum : p ∣ 1 + p ^ n.factorization p := hd.trans ⟨2, by omega⟩
        exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p (by omega))).mp hd_sum)
      exact (hA₂ n hn hp_mem hv2 ⟨m, hm⟩ hv2_eq1 (by omega) (by omega) hhalf_dvd hcop).trans
        ((le_max_left A₂ A₃).trans (le_max_right _ _))
    · have hv3 : 3 ≤ n.factorization p := by obtain ⟨k, hk⟩ := hodd; omega
      obtain ⟨hd1p, hq21, hqodd⟩ := odd_shift_quotient hp5 hp_odd hv3 hodd
      have hq_dvd_2n : (1 + p ^ n.factorization p) / (1 + p) ∣ 2 * n :=
        (Nat.div_dvd_of_dvd hd1p).trans hd_2n
      have hq_dvd_n : (1 + p ^ n.factorization p) / (1 + p) ∣ n := by
        have hcop2 : Nat.Coprime ((1 + p ^ n.factorization p) / (1 + p)) 2 :=
          (Nat.odd_iff.mpr hqodd).coprime_two_right
        exact hcop2.dvd_of_dvd_mul_left hq_dvd_2n
      have hcop_p : Nat.Coprime p ((1 + p ^ n.factorization p) / (1 + p)) :=
        hp.coprime_iff_not_dvd.mpr fun hd => by
          have hd_sum : p ∣ 1 + p ^ n.factorization p := hd.trans (Nat.div_dvd_of_dvd hd1p)
          exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p (by omega))).mp hd_sum)
      have h4_mod3 : p % 4 = 3 → 4 ∣ 1 + p ^ n.factorization p := by
        intro hp4
        obtain ⟨k, hk⟩ := hodd
        have hsq : p ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, hp4]
        have hpow : p ^ (2 * k + 1) % 4 = 3 := by
          rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp4]; decide
        rw [hk]
        exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hpow])
      exact (hA₃ n hn hp_mem hv3 hodd hd1p hq21 hqodd hq_dvd_n hcop_p h4_mod3).trans
        ((le_max_right A₂ A₃).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R5_H2_R1
