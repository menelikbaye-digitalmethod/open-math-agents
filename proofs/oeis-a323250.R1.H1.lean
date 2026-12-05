import OMAReductions.R_oeis_a323250_R1
import Mathlib

/-!
# Proof of `oeis-a323250.R1.H1`

Establishes the local prime-power cofactor bounds (`p^2 < r^3`, exponential bound
`r ≤ 2^t → e < 3*t + 7`, and reduced congruence) for `OEIS A323250`.
-/

private lemma card_divisors_le_self (r : ℕ) : r.divisors.card ≤ r := by
  by_cases hr : r = 0
  · subst hr
    simp
  · have hsub : r.divisors ⊆ Finset.Icc 1 r := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hr),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hd.1⟩
    calc
      r.divisors.card ≤ (Finset.Icc 1 r).card := Finset.card_le_card hsub
      _ = r := by simp

private lemma card_divisors_prime_pow_mul {p e r : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ r) :
    (p ^ e * r).divisors.card = (e + 1) * r.divisors.card := by
  have hcop : (p ^ e).Coprime r := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
  rw [← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply,
    OMA.R_oeis_a323250_R1.tau_pow hp]

private lemma add_three_le_three_pow_succ (m : ℕ) : m + 3 ≤ 3 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ']
    omega

private lemma linear_lt_two_pow_base (t : ℕ) : 3 * t + 8 < 2 ^ (2 * t + 4) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hstep : 2 * (t + 1) + 4 = (2 * t + 4) + 2 := by omega
    rw [hstep, pow_add]
    norm_num
    omega

private lemma linear_lt_two_pow (t j : ℕ) : 3 * t + 8 + j < 2 ^ (2 * t + 4 + j) := by
  induction j with
  | zero => simpa using linear_lt_two_pow_base t
  | succ j ih =>
    have hstep : 2 * t + 4 + (j + 1) = (2 * t + 4 + j) + 1 := by omega
    rw [hstep, pow_succ]
    omega

theorem OMA.solution : OMA.R_oeis_a323250_R1.H1 := by
  intro p e r hp he hr2 hndvd hcong
  have hred := OMA.R_oeis_a323250_R1.local_reduced hp he hndvd hcong
  have hcof := OMA.R_oeis_a323250_R1.local_cofactor hp hndvd hcong
  have hsig : p ^ e < ∑ d ∈ (p ^ e).divisors, d :=
    OMA.R_oeis_a323250_R1.pow_lt_sigma hp (by omega)
  have htau : (p ^ e * r).divisors.card = (e + 1) * r.divisors.card :=
    card_divisors_prime_pow_mul hp hndvd
  have hrd : r.divisors.card ≤ r := card_divisors_le_self r
  refine ⟨?_, ?_, hred⟩
  · by_contra! hle
    have h8 : 8 ≤ r ^ 3 := by simpa using Nat.pow_le_pow_left hr2 3
    have hp3 : 3 ≤ p := by nlinarith
    have hr_lt_p : r < p := by
      by_contra! hpr
      have hp_cube : p ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hpr 3
      rw [pow_succ p 2] at hp_cube
      nlinarith
    have hlhs : p ^ (e - 2) * r ^ 3 < ∑ d ∈ (p ^ e).divisors, d := by
      have h1 : p ^ (e - 2) * r ^ 3 ≤ p ^ (e - 2) * p ^ 2 :=
        Nat.mul_le_mul_left _ hle
      have h2 : p ^ (e - 2) * p ^ 2 = p ^ e := by
        rw [← pow_add]
        congr 1
        omega
      omega
    have he_pow3 : e + 1 ≤ 3 * p ^ (e - 2) := by
      have hm := add_three_le_three_pow_succ (e - 2)
      rw [pow_succ'] at hm
      have hp_pow : 3 ^ (e - 2) ≤ p ^ (e - 2) := Nat.pow_le_pow_left hp3 (e - 2)
      have he_eq : e - 2 + 3 = e + 1 := by omega
      nlinarith
    have he_pow1 : e + 1 ≤ p ^ (e - 1) := by
      have hsub : e - 1 = (e - 2) + 1 := by omega
      rw [hsub, pow_succ']
      nlinarith
    have hrhs : (p ^ e * r).divisors.card < ∑ d ∈ (p ^ e).divisors, d := by
      rw [htau]
      have hrd_lt : r.divisors.card < p := lt_of_le_of_lt hrd hr_lt_p
      have hmul1 : (e + 1) * r.divisors.card ≤ p ^ (e - 1) * (p - 1) :=
        Nat.mul_le_mul he_pow1 (by omega)
      have hp_pos : 0 < p ^ (e - 1) := pow_pos hp.pos (e - 1)
      have hmul2 : p ^ (e - 1) * (p - 1) < p ^ (e - 1) * p :=
        Nat.mul_lt_mul_of_pos_left (by omega) hp_pos
      have hpe : p ^ (e - 1) * p = p ^ e := by
        rw [← pow_succ]
        congr 1
        omega
      omega
    have heq : p ^ (e - 2) * r ^ 3 = (e + 1) * r.divisors.card := by
      rw [← htau]
      exact hred.eq_of_lt_of_lt hlhs hrhs
    have h3r_lt : 3 * r < r ^ 3 := by
      rw [pow_succ r 2]
      nlinarith
    have hp_pos2 : 0 < p ^ (e - 2) := pow_pos hp.pos (e - 2)
    have hlt_strict : (e + 1) * r.divisors.card < p ^ (e - 2) * r ^ 3 := by
      calc
        (e + 1) * r.divisors.card ≤ (3 * p ^ (e - 2)) * r := Nat.mul_le_mul he_pow3 hrd
        _ = p ^ (e - 2) * (3 * r) := by ring
        _ < p ^ (e - 2) * r ^ 3 := Nat.mul_lt_mul_of_pos_left h3r_lt hp_pos2
    omega
  · intro t hr_le
    by_contra! he_ge
    have hlhs : r ^ 3 < ∑ d ∈ (p ^ e).divisors, d := by
      have h1 : r ^ 3 ≤ (2 ^ t) ^ 3 := Nat.pow_le_pow_left hr_le 3
      have h2 : (2 ^ t) ^ 3 = 2 ^ (3 * t) := by rw [← pow_mul, mul_comm]
      have h3 : 2 ^ (3 * t) < 2 ^ e := Nat.pow_lt_pow_right (by decide) (by omega)
      have h4 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      omega
    have hrhs : (p ^ e * r).divisors.card * p ^ 3 < ∑ d ∈ (p ^ e).divisors, d := by
      rw [htau]
      have hj : e - 3 = (2 * t + 4 + (e - (3 * t + 7))) + t := by omega
      have hlin : e + 1 < 2 ^ (2 * t + 4 + (e - (3 * t + 7))) := by
        have h := linear_lt_two_pow t (e - (3 * t + 7))
        omega
      have hmul_lt : (e + 1) * 2 ^ t < 2 ^ (e - 3) := by
        rw [hj, pow_add]
        exact Nat.mul_lt_mul_of_pos_right hlin (pow_pos (by decide) t)
      have hpow_le : 2 ^ (e - 3) ≤ p ^ (e - 3) := Nat.pow_le_pow_left hp.two_le (e - 3)
      have hrd_le : (e + 1) * r.divisors.card ≤ (e + 1) * 2 ^ t :=
        Nat.mul_le_mul_left (e + 1) (hrd.trans hr_le)
      have hlt_pe3 : (e + 1) * r.divisors.card < p ^ (e - 3) :=
        lt_of_le_of_lt hrd_le (lt_of_lt_of_le hmul_lt hpow_le)
      have hp3_pos : 0 < p ^ 3 := pow_pos hp.pos 3
      have hlt_pe : (e + 1) * r.divisors.card * p ^ 3 < p ^ e := by
        calc
          (e + 1) * r.divisors.card * p ^ 3 < p ^ (e - 3) * p ^ 3 :=
            Nat.mul_lt_mul_of_pos_right hlt_pe3 hp3_pos
          _ = p ^ e := by
            rw [← pow_add]
            congr 1
            omega
      omega
    have heq : r ^ 3 = (p ^ e * r).divisors.card * p ^ 3 :=
      hcof.eq_of_lt_of_lt hlhs hrhs
    have hdvd3 : p ∣ r ^ 3 := ⟨(p ^ e * r).divisors.card * p ^ 2, by rw [heq]; ring⟩
    exact hndvd (hp.dvd_of_dvd_pow hdvd3)
