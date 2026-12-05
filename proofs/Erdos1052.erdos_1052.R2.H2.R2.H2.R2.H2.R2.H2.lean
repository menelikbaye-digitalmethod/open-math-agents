import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2
import Mathlib

namespace Scratch1052R2H2

open scoped BigOperators

private lemma two_mul_dvd_of_odd_prime_pair {q p r : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hp : p.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hr3 : 3 ≤ r) (hdiv : p * r ∣ 1 + q) :
    2 * (p * r) ∣ 1 + q := by
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have h2q : 2 ∣ 1 + q := by
    rcases hqodd with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩
  have hcp : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hcr : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h
    omega
  exact (hcp.mul_right hcr).mul_dvd_of_dvd_of_dvd h2q hdiv

theorem r2_h2 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → 3 ≤ min p r →
          p * r ∣ ordCompl[2] (1 + q) ∧ 2 * (min p r) ^ 2 ≤ 1 + q := by
  intro c _ _ a S b u _ _ hsub hS q hq p r hp hr hdiv h3
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
  have hp3 : 3 ≤ p := le_trans h3 (min_le_left p r)
  have hr3 : 3 ≤ r := le_trans h3 (min_le_right p r)
  have h2pr : 2 * (p * r) ∣ 1 + q :=
    two_mul_dvd_of_odd_prime_pair (hS q hq).1 hq3 hp hr hp3 hr3 hdiv
  have hle : 2 * (p * r) ≤ 1 + q := Nat.le_of_dvd (by omega) h2pr
  have hsq : 2 * (min p r) ^ 2 ≤ 1 + q := by
    have hmul : (min p r) ^ 2 ≤ p * r := by
      rw [sq]; exact Nat.mul_le_mul (min_le_left p r) (min_le_right p r)
    omega
  have hcp : Nat.Coprime (2 ^ (1 + q).factorization 2) p :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega).pow_left _
  have hcr : Nat.Coprime (2 ^ (1 + q).factorization 2) r :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h
      omega).pow_left _
  have hcop : Nat.Coprime (p * r) (2 ^ (1 + q).factorization 2) := (hcp.mul_right hcr).symm
  have hfac : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  exact ⟨by rw [← hfac] at hdiv; exact hcop.dvd_of_dvd_mul_left hdiv, hsq⟩

end Scratch1052R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2.H2 := Scratch1052R2H2.r2_h2
