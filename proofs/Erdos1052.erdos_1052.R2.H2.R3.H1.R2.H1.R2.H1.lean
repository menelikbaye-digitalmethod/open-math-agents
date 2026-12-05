import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H1: Mersenne-type seeds are 7 mod 8 and 1 mod 3; quadratic characters of -1 and -2 exclude divisors of 2 ^ a + 1

namespace OMA.P_Erdos1052_mersenneseed

theorem q_facts (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (hc : ordCompl[2] (1 + q) = 1) :
    q % 8 = 7 ∧ q % 3 = 1 := by
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hm
  obtain ⟨v, hv⟩ : ∃ v, v = (1 + q).factorization 2 := ⟨_, rfl⟩
  rw [← hv] at hm
  have hv3 : 3 ≤ v := by
    by_contra h
    have h2 : v ≤ 2 := by omega
    interval_cases v <;> norm_num at hm <;> omega
  have h8 : 8 ∣ 1 + q := by
    rw [← hm]
    exact Dvd.dvd.trans (by norm_num : (8 : ℕ) ∣ 2 ^ 3) (pow_dvd_pow 2 hv3)
  have hn3 : ¬ 3 ∣ 1 + q := by
    rw [← hm]
    intro h
    have h2 := Nat.prime_three.dvd_of_dvd_pow h
    omega
  have hq3 : ¬ 3 ∣ q := by
    intro h
    have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
    omega
  constructor <;> omega

theorem odd_case (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ 2 ^ a + 1) (ha : ¬ Even a) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hdvd
  push_cast at h0
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · exact absurd (even_two_mul k) ha
  · have hsq : IsSquare (-2 : ZMod p) := ⟨2 ^ (k + 1), by linear_combination (-2 : ZMod p) * h0⟩
    exact (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq

theorem no_dvd (p a : ℕ) (hp : p.Prime) (h8 : 8 ∣ 1 + p) : ¬ p ∣ 2 ^ a + 1 := by
  intro hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases ha : Even a
  · obtain ⟨k, rfl⟩ := ha
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (k + k) + 1) p).mpr hdvd
    push_cast at h0
    have hsq : IsSquare (-1 : ZMod p) := ⟨2 ^ k, by linear_combination (-1 : ZMod p) * h0⟩
    have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega
  · have h := odd_case p a hp (by omega) hdvd ha
    omega

theorem step : (∀ q : ℕ, q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 → q % 8 = 7 ∧ q % 3 = 1) ∧
  (∀ p a : ℕ, p.Prime → 8 ∣ 1 + p → ¬ p ∣ 2 ^ a + 1) ∧
  (∀ p q a : ℕ, p.Prime → q.Prime → 3 < q → ordCompl[2] (1 + q) = 1 →
    1 + p = 2 * q → p % 8 = 5 ∧ p % 3 = 1 ∧ (p ∣ 2 ^ a + 1 → Even a)) := by
  refine ⟨q_facts, no_dvd, ?_⟩
  intro p q a hp hq h3 hc hpq
  obtain ⟨h7, h1⟩ := q_facts q hq h3 hc
  refine ⟨by omega, by omega, ?_⟩
  intro hdvd
  by_contra ha
  have h := odd_case p a hp (by omega) hdvd ha
  omega

end OMA.P_Erdos1052_mersenneseed

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2.H1 :=
  OMA.P_Erdos1052_mersenneseed.step
