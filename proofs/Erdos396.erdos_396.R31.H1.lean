import OMAReductions.R_Erdos396_erdos_396_R31
import Mathlib

-- Step Erdos396.erdos_396.R31.H1: the (n / 2, n] carry zone (valuation of centralBinom n at a
-- prime p with p ≤ n < 2 p is [3 p ≤ 2 n]) and the resulting divisibility criterion.
-- Credit: @faddat (helper lemmas from our own Erdos396.erdos_396.R37.H1 proof)

/-! Legendre for `n < p * p` and Kummer with one digit (`Nat.factorization_choose'`, bound 2);
the criterion sorts each prime above the cutoff into `p > n` (valuation 0), `3 p ≤ 2 n`
(central valuation 1, falling-factorial valuation at most 1) or `2 n < 3 p` (central valuation 0). -/

namespace E396R31H1

theorem fact_small {n p : ℕ} (hp : p.Prime) (hn : n < p * p) :
    (n.factorial).factorization p = n / p := by
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by norm_num) (by rw [pow_two]; exact hn)
  rw [Nat.factorization_factorial hp hlog, show Finset.Ico 1 2 = {1} by decide,
    Finset.sum_singleton, pow_one]

theorem dfne {k n : ℕ} (hkn : k < n) : n.descFactorial (k + 1) ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

theorem vdf {k n p : ℕ} (hp : p.Prime) (hkn : k < n) (hn : n < p * p) :
    (n.descFactorial (k + 1)).factorization p = n / p - (n - (k + 1)) / p := by
  have h := Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega)
  have h2 := congrArg (fun x => x.factorization p) h
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (dfne hkn), Finsupp.add_apply,
    fact_small hp hn, fact_small hp (by omega)] at h2
  omega

theorem vdf_le {k n p : ℕ} (hp : p.Prime) (hkn : k < n) (hkp : k < p) (hn : n < p * p) :
    (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  rw [vdf hp hkn hn]
  have hp0 : 0 < p := hp.pos
  have h1 : n / p * p ≤ n := Nat.div_mul_le_self n p
  have h2 : (n / p - 1) * p ≤ n - (k + 1) := by
    rw [Nat.sub_one_mul]; omega
  have h3 : n / p - 1 ≤ (n - (k + 1)) / p := (Nat.le_div_iff_mul_le hp0).mpr h2
  omega

theorem cb2 {n p : ℕ} (hp : p.Prime) (h : 2 * n < p * p) :
    (n.centralBinom).factorization p = if p ≤ 2 * (n % p) then 1 else 0 := by
  have hlog : Nat.log p (n + n) < 2 :=
    Nat.log_lt_of_lt_pow' (by norm_num) (by rw [pow_two]; omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog,
    show Finset.Ico 1 2 = {1} by decide, Finset.filter_singleton, pow_one, ← two_mul]
  split_ifs <;> simp

theorem part1 (m k n p : ℕ) (hm : 1 ≤ m) (hkn : k < n) (hp : p.Prime) (hmp : 2 * (m + 1) ≤ p)
    (hkp : k < p) (hlo : m * p ≤ n) (hhi : n < (m + 1) * p) :
    (n.centralBinom).factorization p = (if (2 * m + 1) * p ≤ 2 * n then 1 else 0) ∧
    (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  have e1 : 2 * (m + 1) * p ≤ p * p := Nat.mul_le_mul_right p hmp
  have e2 : 2 * (m + 1) * p = 2 * ((m + 1) * p) := mul_assoc _ _ _
  have e4 : (m + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
  have hq : n / p = m := Nat.div_eq_of_lt_le hlo hhi
  have hr : p * m + n % p = n := by have := Nat.div_add_mod n p; rwa [hq] at this
  have e3 : (2 * m + 1) * p = 2 * (m * p) + p := by ring
  have e5 : p * m = m * p := mul_comm _ _
  constructor
  · rw [cb2 hp (by omega), e3]
    split_ifs <;> omega
  · exact vdf_le hp hkn hkp (by omega)

theorem clause1 (k n p : ℕ) (h4 : 4 < p) (hp : p.Prime) (hlo : p ≤ n) (hhi : n < 2 * p) :
    (n.centralBinom).factorization p = (if 3 * p ≤ 2 * n then 1 else 0) ∧
    (k < p → (n.descFactorial (k + 1)).factorization p ≤ 1) := by
  by_cases hkn : k < n
  · refine ⟨?_, fun hkp => ?_⟩
    · have := (part1 1 0 n p le_rfl (by omega) hp (by omega) (by omega) (by omega) (by omega)).1
      simpa using this
    · exact (part1 1 k n p le_rfl hkn hp (by omega) hkp (by omega) (by omega)).2
  · refine ⟨?_, fun _ => ?_⟩
    · have := (part1 1 0 n p le_rfl (by omega) hp (by omega) (by omega) (by omega) (by omega)).1
      simpa using this
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp

end E396R31H1

open E396R31H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R31.H1 := by
  refine ⟨clause1, ?_⟩
  intro k n hkn
  have hkn' : k < n := by omega
  have h4n : 4 < n := by omega
  rw [← Nat.factorization_le_iff_dvd (dfne hkn') (Nat.centralBinom_ne_zero n), Finsupp.le_def]
  constructor
  · intro h
    refine ⟨fun p _ _ => h p, fun p hp h3 hpn hdvd => ?_⟩
    have h5 : 4 < p := by
      have := hp.two_le
      have : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
      omega
    have hc := (clause1 k n p h5 hp hpn (by omega)).1
    rw [if_neg (by omega)] at hc
    have hv := h p
    rw [hc] at hv
    have := (hp.dvd_iff_one_le_factorization (dfne hkn')).mp hdvd
    omega
  · rintro ⟨h1, h2⟩ p
    by_cases hp : p.Prime
    · by_cases hc : p ≤ max (max k 4) (n / 2)
      · exact h1 p hp hc
      · have hkp : k < p := by omega
        have h4 : 4 < p := by omega
        have hn2 : n < 2 * p := by omega
        by_cases hpn : n < p
        · rw [vdf hp hkn' (by nlinarith)]
          rw [Nat.div_eq_of_lt hpn, Nat.div_eq_of_lt (by omega)]
          simp
        · push_neg at hpn
          obtain ⟨hcb, hdf⟩ := clause1 k n p h4 hp hpn hn2
          by_cases h3 : 3 * p ≤ 2 * n
          · rw [hcb, if_pos h3]; exact hdf hkp
          · have hnd := h2 p hp (by omega) hpn
            have : (n.descFactorial (k + 1)).factorization p = 0 := by
              by_contra hne
              exact hnd ((hp.dvd_iff_one_le_factorization (dfne hkn')).mpr (by omega))
            rw [this]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
