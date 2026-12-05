import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2

/-- Relative to the squared-prime baseline, promoting a prime to exponent
one multiplies the upper bound by p*(p+1)/(p^2+1), decreasing for p ≥ 3.
Thus the largest two promotions are at 3 and 5. The tail over primes at
least 7 is bounded by the telescoping product of k^2/(k^2-1) for k ≥ 7,
giving the ratio (4/3)*(6/5)*(7/6) = 28/15 < 15/8. -/
def H1 : Prop :=
  ∀ n : ℕ, (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card = 2 →
    8 * (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≤
      15 * (∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
      padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2.H2 := by
  rintro hOdd ⟨A, hMany⟩
  refine ⟨max 3 A, fun n hn htwo => ?_⟩
  by_cases h : 3 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card
  · exact (hMany n hn h).trans (le_max_right _ _)
  apply le_trans _ (le_max_left 3 A)
  rw [← Nat.factorization_def n Nat.prime_two]
  by_contra! ha
  have hmem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  let q := 2 ^ n.factorization 2
  let m := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p
  let s := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
  have hm : q * m = n :=
    (Finset.mul_prod_erase _ _ hmem).trans
      (OMA.R_Erdos1052_erdos_1052_R4.prod_ppow_eq hn.2.ne')
  have hs : (1 + q) * s = 2 * n :=
    (Finset.mul_prod_erase _ _ hmem).trans
      (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  have hratio : 8 * s ≤ 15 * m := hOdd n (by omega)
  have hscaled := Nat.mul_le_mul_left (1 + q) hratio
  rw [← hm] at hs
  have hqm : q * m ≤ 15 * m := by nlinarith only [hs, hscaled]
  have hmpos : 0 < m := by
    by_contra! hz
    have : m = 0 := by omega
    simp [this] at hm
    exact hn.2.ne' hm.symm
  have hq : q ≤ 15 := Nat.le_of_mul_le_mul_right hqm hmpos
  have hlarge : 2 ^ 4 ≤ q := Nat.pow_le_pow_right (by decide) ha
  omega


end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2
