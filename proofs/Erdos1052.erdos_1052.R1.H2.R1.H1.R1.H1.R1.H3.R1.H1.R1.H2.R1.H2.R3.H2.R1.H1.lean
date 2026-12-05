import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1: 2-adic valuation count: 2 * (p + 1) divides the left side, the odd part of the right side is coprime to 2

namespace OMA.P_Erdos1052_twoadic764

theorem step : ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    ∀ p ∈ P, 3 ∣ p + 1 → (p + 1).factorization 2 ≤ m := by
  intro m _ _ P hP _ heq p hp _
  have h2 : 2 ∣ 1 + 3 ^ 764 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.pow_mod]; norm_num)
  have hv : 2 ^ (p + 1).factorization 2 ∣ p + 1 := Nat.ordProj_dvd (p + 1) 2
  have hpp : p + 1 ∣ ∏ p ∈ P, (p + 1) := Finset.dvd_prod_of_mem (fun p => p + 1) hp
  have h1 : 2 ^ ((p + 1).factorization 2 + 1) ∣ 2 ^ (m + 1) * (3 ^ 764 * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← heq, pow_succ, mul_comm (2 ^ _) 2]
    exact mul_dvd_mul (Dvd.dvd.mul_left h2 _) (hv.trans hpp)
  have hc : Nat.Coprime (2 ^ ((p + 1).factorization 2 + 1)) (3 ^ 764 * ∏ p ∈ P, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right 764 (by decide : Nat.Coprime 2 3)
    · exact Nat.Coprime.prod_right
        (fun q hq => (Nat.coprime_primes Nat.prime_two (hP q hq).1).2 (hP q hq).2.symm)
  have h3 := hc.dvd_of_dvd_mul_right h1
  have h4 := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h3
  omega

end OMA.P_Erdos1052_twoadic764

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1.H1 :=
  OMA.P_Erdos1052_twoadic764.step
