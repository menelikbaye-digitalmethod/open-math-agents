import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4
import Mathlib

/-!
# Base-p High-Digit Carry Reduction, Small-Prime Closure, and Upper-Band Elimination

We reduce `OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4.H2` orthogonally (slot `.R2`) by
eliminating all `padicValNat`, `Nat.log`, `Finset.sum`, and floor-difference expressions from
the remaining open core `H2`, while unconditionally proving in `main`:
1. Complete small-prime closure (`p ≤ k + 1`): from `(k + 1).factorial ^ 2 ∣ n + 1`, we prove
   `padicValNat p (n - i) = padicValNat p (i + 1)` for all `i ≤ k`,
   `∑ i ∈ range (k + 1), padicValNat p (i + 1) = padicValNat p (k + 1).factorial`,
   `2 * padicValNat p (k + 1).factorial ≤ Nat.log p (2 * n)`, and that all bottom
   `2 * padicValNat p (k + 1).factorial` base-`p` digits of `n` equal `p - 1` (each satisfying
   `p ≤ 2 * (p - 1)`), discharging every small prime via `H1`.
2. Complete medium-prime Pomerance `j = 1` closure (`k + 1 < p ≤ 2 * i`, `¬ p ^ 2 ∣ n - i`):
   from `p ∣ n - i` and `i < p`, we derive `n % p = i`, so digit `r = 0` satisfies
   `p ≤ 2 * ((n / p ^ 0) % p)`, discharging every simple medium prime via `H1`.
3. Complete upper-band `j = 2` closure (`n < p ^ 2 ≤ 2 * n`, i.e., `√n < p ≤ √(2 * n)`):
   we prove directly that `2 ∈ Icc 1 (Nat.log p (2 * n))`, `n / p ^ 2 = 0`, and
   `1 ≤ (2 * n) / p ^ 2`, giving a carry at `j = 2` unconditionally.
4. Clean 2-hypothesis split:
   - `H1` (directly provable): the count of base-`p` high digits `r < Nat.log p (2 * n)` with
     `p ≤ 2 * ((n / p ^ r) % p)` is bounded above by the Legendre floor-difference carry sum.
   - `H2` (purely elementary arithmetic): cofinal existence of `(k, n)` with
     `(k + 1).factorial ^ 2 ∣ n + 1`, large-prime squarefreeness `¬ p ^ 2 ∣ n - i` for all
     `p > k + 1`, and for `p > max (k + 1) (2 * i)` dividing `n - i`, smoothness `p ^ 2 ≤ 2 * n`
     together with a high base-`p` digit `r ≥ 1` whenever `p ^ 2 ≤ n`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R2

open Finset

/-- Base-p high-digit count lower bound for the Legendre floor-difference carry sum. -/
def H1 : Prop :=
  ∀ (n p : ℕ), p.Prime →
    ((range (Nat.log p (2 * n))).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card ≤
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- Elementary large-prime-squarefree, sqrt(2n)-smooth, high-digit existence along (k+1)!^2 | n+1. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ 2 ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, ¬ p ^ 2 ∣ n - i) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, 2 * i < p → p ∣ n - i →
      p ^ 2 ≤ 2 * n ∧ (p ^ 2 ≤ n → ∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * ((n / p ^ r) % p)))

section Helpers

private lemma sum_padicValNat_succ {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), add_comm]

private lemma padicValNat_sub_eq_of_pow_dvd {p n i a : ℕ} (hp : p.Prime)
    (hin : i < n) (ha : a = padicValNat p (i + 1)) (hdvd : p ^ (a + 1) ∣ n + 1) :
    padicValNat p (n - i) = a := by
  have : Fact p.Prime := ⟨hp⟩
  have hni_ne : n - i ≠ 0 := by omega
  have hi_ne : i + 1 ≠ 0 := Nat.succ_ne_zero i
  have hpa_i : p ^ a ∣ i + 1 := ha ▸ pow_padicValNat_dvd
  have hpa_n1 : p ^ a ∣ n + 1 := (pow_dvd_pow p (Nat.le_succ a)).trans hdvd
  have hsub_eq : n - i = (n + 1) - (i + 1) := by omega
  have hpa_ni : p ^ a ∣ n - i := hsub_eq ▸ Nat.dvd_sub hpa_n1 hpa_i
  have hge : a ≤ padicValNat p (n - i) := (padicValNat_dvd_iff_le hni_ne).mp hpa_ni
  have hnot : ¬ p ^ (a + 1) ∣ n - i := by
    intro h
    have hi_eq : i + 1 = (n + 1) - (n - i) := by omega
    have hdiv_i : p ^ (a + 1) ∣ i + 1 := hi_eq ▸ Nat.dvd_sub hdvd h
    have hle_i : a + 1 ≤ padicValNat p (i + 1) := (padicValNat_dvd_iff_le hi_ne).mp hdiv_i
    omega
  have hle : padicValNat p (n - i) ≤ a := by
    by_contra hgt
    have hge1 : a + 1 ≤ padicValNat p (n - i) := by omega
    exact hnot ((padicValNat_dvd_iff_le hni_ne).mpr hge1)
  omega

private lemma digit_eq_sub_one_of_pow_dvd {p n r : ℕ} (hp : p.Prime)
    (hdvd : p ^ (r + 1) ∣ n + 1) : (n / p ^ r) % p = p - 1 := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hn_eq : n = p ^ r * (p * (q - 1) + (p - 1)) + (p ^ r - 1) := by
    have h1 : p ^ (r + 1) * q = p ^ r * (p * (q - 1) + p) := by
      rw [pow_succ]
      have hq1 : q = (q - 1) + 1 := by omega
      conv_lhs => rw [hq1]
      ring
    have h2 : p ^ r * (p * (q - 1) + (p - 1)) + (p ^ r - 1) + 1 = p ^ r * (p * (q - 1) + p) := by
      have hp1 : p - 1 + 1 = p := by omega
      have hpr1 : p ^ r - 1 + 1 = p ^ r := by omega
      calc p ^ r * (p * (q - 1) + (p - 1)) + (p ^ r - 1) + 1
          = p ^ r * (p * (q - 1) + (p - 1)) + p ^ r := by omega
        _ = p ^ r * (p * (q - 1) + (p - 1) + 1) := by ring
        _ = p ^ r * (p * (q - 1) + p) := by rw [add_assoc, hp1]
    omega
  have hdiv : n / p ^ r = p * (q - 1) + (p - 1) := by
    rw [hn_eq, Nat.mul_add_div hpr_pos, Nat.div_eq_of_lt (by omega), add_zero]
  rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma padicValNat_eq_one_of_dvd_not_sq {p m : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (h1 : p ∣ m) (h2 : ¬ p ^ 2 ∣ m) : padicValNat p m = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hge : 1 ≤ padicValNat p m := one_le_padicValNat_of_dvd hm h1
  have hlt : ¬ 2 ≤ padicValNat p m := fun h => h2 ((padicValNat_dvd_iff_le hm).mpr h)
  omega

private lemma high_digit_lt_log {p n r : ℕ} (hp : p.Prime)
    (hdig : p ≤ 2 * ((n / p ^ r) % p)) : r < Nat.log p (2 * n) := by
  have hpow : p ^ (r + 1) ≤ 2 * n := by
    have hmod_le : (n / p ^ r) % p ≤ n / p ^ r := Nat.mod_le _ _
    have hdiv_mul : (n / p ^ r) * p ^ r ≤ n := Nat.div_mul_le_self n (p ^ r)
    calc p ^ (r + 1) = p * p ^ r := by rw [pow_succ, mul_comm]
      _ ≤ 2 * ((n / p ^ r) % p) * p ^ r := Nat.mul_le_mul_right (p ^ r) hdig
      _ ≤ 2 * (n / p ^ r) * p ^ r := Nat.mul_le_mul_right (p ^ r) (Nat.mul_le_mul_left 2 hmod_le)
      _ = 2 * ((n / p ^ r) * p ^ r) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hdiv_mul
  have hle : r + 1 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hpow
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hkn, hfac, hsqf, hlarge⟩ := h2 K
  refine ⟨k, hK, n, hkn, ?_, ?_⟩
  · -- Small primes p ≤ k + 1: closed unconditionally via (k + 1)! ^ 2 ∣ n + 1 and H1
    intro p hp hpk
    have : Fact p.Prime := ⟨hp⟩
    let e : ℕ := padicValNat p (k + 1).factorial
    have he_pos : 1 ≤ e :=
      one_le_padicValNat_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos hpk)
    have hp2e_dvd : p ^ (2 * e) ∣ n + 1 := by
      have hpe : p ^ e ∣ (k + 1).factorial := pow_padicValNat_dvd
      have hsq : (p ^ e) ^ 2 ∣ (k + 1).factorial ^ 2 := pow_dvd_pow_of_dvd hpe 2
      rw [← pow_mul, mul_comm] at hsq
      exact hsq.trans hfac
    have hval_eq : ∀ i ∈ range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have ha_le : padicValNat p (i + 1) ≤ e := by
        have hidvd : i + 1 ∣ (k + 1).factorial := Nat.dvd_factorial (Nat.succ_pos i) (by omega)
        have hpa : p ^ padicValNat p (i + 1) ∣ (k + 1).factorial :=
          pow_padicValNat_dvd.trans hidvd
        exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp hpa
      have hpow_dvd : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 :=
        (pow_dvd_pow p (by omega)).trans hp2e_dvd
      exact padicValNat_sub_eq_of_pow_dvd hp (by omega) rfl hpow_dvd
    have hlhs : ∑ i ∈ range (k + 1), padicValNat p (n - i) = e := by
      rw [Finset.sum_congr rfl hval_eq, sum_padicValNat_succ hp (k + 1)]
    have h2e_log : 2 * e ≤ Nat.log p (2 * n) := by
      have hle_n1 : p ^ (2 * e) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hp2e_dvd
      have hn1 : 1 ≤ n := by omega
      exact Nat.le_log_of_pow_le hp.one_lt (by omega)
    have hsub : range (2 * e) ⊆
        (range (Nat.log p (2 * n))).filter (fun r => p ≤ 2 * ((n / p ^ r) % p)) := by
      intro r hr
      have hrlt : r < 2 * e := Finset.mem_range.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hdvd_r : p ^ (r + 1) ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hp2e_dvd
      rw [digit_eq_sub_one_of_pow_dvd hp hdvd_r]
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hcard : 2 * e ≤
        ((range (Nat.log p (2 * n))).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card := by
      simpa using Finset.card_le_card hsub
    rw [hlhs]
    exact (by omega : e ≤ 2 * e).trans (hcard.trans (h1 n p hp))
  · -- Large primes p > k + 1: split into ¬ p ∣ n-i, medium p ≤ 2*i, upper-band n < p^2 ≤ 2*n, and p^2 ≤ n
    intro p hp hkp i hik
    by_cases hpdvd : p ∣ n - i
    · have hni_ne : n - i ≠ 0 := by omega
      have hval1 : padicValNat p (n - i) = 1 :=
        padicValNat_eq_one_of_dvd_not_sq hp hni_ne hpdvd (hsqf p hp hkp i hik)
      rw [hval1]
      by_cases hmed : p ≤ 2 * i
      · -- Medium prime k + 1 < p ≤ 2 * i: Pomerance j = 1 (digit r = 0) closure via H1
        have hmod : n % p = i := by
          obtain ⟨q, hq⟩ := hpdvd
          have hn_eq : n = p * q + i := by omega
          rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hdig0 : p ≤ 2 * ((n / p ^ 0) % p) := by simpa [hmod] using hmed
        have h0_mem : 0 ∈ (range (Nat.log p (2 * n))).filter (fun r => p ≤ 2 * ((n / p ^ r) % p)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (high_digit_lt_log hp hdig0), hdig0⟩
        have hcard1 : 1 ≤ ((range (Nat.log p (2 * n))).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card :=
          Finset.card_pos.mpr ⟨0, h0_mem⟩
        exact hcard1.trans (h1 n p hp)
      · -- Large prime p > max (k + 1) (2 * i)
        obtain ⟨hp2_le, hlow⟩ := hlarge p hp hkp i hik (by omega) hpdvd
        by_cases hle_n : p ^ 2 ≤ n
        · -- p^2 ≤ n: high base-p digit r ≥ 1 closes via H1
          obtain ⟨r, _hr1, hdig⟩ := hlow hle_n
          have hr_mem : r ∈ (range (Nat.log p (2 * n))).filter (fun r => p ≤ 2 * ((n / p ^ r) % p)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (high_digit_lt_log hp hdig), hdig⟩
          have hcard1 : 1 ≤ ((range (Nat.log p (2 * n))).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card :=
            Finset.card_pos.mpr ⟨r, hr_mem⟩
          exact hcard1.trans (h1 n p hp)
        · -- Upper band n < p^2 ≤ 2*n: direct j = 2 carry closure
          have h2_log : 2 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hp2_le
          have h2_mem : 2 ∈ Icc 1 (Nat.log p (2 * n)) := Finset.mem_Icc.mpr ⟨by omega, h2_log⟩
          have hdiv_n : n / p ^ 2 = 0 := Nat.div_eq_of_lt (by omega)
          have hdiv_2n : 1 ≤ (2 * n) / p ^ 2 := Nat.div_pos hp2_le (pow_pos hp.pos 2)
          have hterm : 1 ≤ (2 * n) / p ^ 2 - 2 * (n / p ^ 2) := by omega
          exact hterm.trans (Finset.single_le_sum (f := fun j => (2 * n) / p ^ j - 2 * (n / p ^ j))
            (fun _ _ => Nat.zero_le _) h2_mem)
    · rw [padicValNat.eq_zero_of_not_dvd hpdvd]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R2
