import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1

/-! Split the repeated prime divisibility in the unitary divisor product. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H1_R1

-- Bound Fermat indices when the factor from two supplies both copies.
def H1 : Prop :=
  ∃ T : ℕ, ∀ n p t : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    p.Prime → p % 3 = 2 → p ∣ Nat.fermatNumber t →
    p ^ 2 ∣ 1 + 2 ^ n.factorization 2 → t ≤ T

-- Bound Fermat indices shared by the factors from two distinct prime powers.
def H2 : Prop :=
  ∃ T : ℕ, ∀ n p t q : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    p.Prime → p % 3 = 2 → p ∣ Nat.fermatNumber t →
    p ∣ 1 + 2 ^ n.factorization 2 → q ∈ n.primeFactors.erase 2 →
    p ∣ 1 + q ^ n.factorization q → t ≤ T

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨Nat.fermatNumber (max A B), ?_⟩
  intro n p t hn h3 hp hmod hsq hF ha
  rw [← Nat.factorization_def n Nat.prime_two, Nat.add_comm] at ha
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  have hprod : p ^ 2 ∣ ∏ q ∈ n.primeFactors, f q := by
    rw [show (∏ q ∈ n.primeFactors, f q) = 2 * n from
      OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1.prod_eq_two_mul hn]
    exact hsq.trans (dvd_mul_left _ _)
  have ht : t ≤ max A B := by
    by_cases hd : p ∣ ∏ q ∈ n.primeFactors.erase 2, f q
    · obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff f).mp hd
      exact (hB n p t q hn h3 hp hmod hF ha hq hdq).trans (le_max_right _ _)
    · have hm : 2 ∈ n.primeFactors := by
        by_contra h
        rw [Finset.erase_eq_of_notMem h] at hd
        exact hd ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hprod)
      rw [← Finset.prod_erase_mul _ f hm] at hprod
      have hc := (hp.coprime_iff_not_dvd.mpr hd).pow_left 2
      exact (hA n p t hn h3 hp hmod hF (hc.dvd_of_dvd_mul_left hprod)).trans (le_max_left _ _)
  apply (Nat.le_of_dvd (by exact Nat.succ_pos _) hF).trans
  unfold Nat.fermatNumber
  gcongr <;> decide

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H1_R1
