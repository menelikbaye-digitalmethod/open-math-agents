import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H2_R2

open Finset

/-- Contribution from the linear divisors of the odd-exponent shifts. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p
    let S := n.primeFactors.filter (fun q => ¬ Even (n.factorization q))
    Nat.gcd C (∏ q ∈ S, (1 + q)) ≤ K

/-- Residual contribution after extracting each linear divisor. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p
    let S := n.primeFactors.filter (fun q => ¬ Even (n.factorization q))
    Nat.gcd C (∏ q ∈ S, ((1 + q ^ n.factorization q) / (1 + q))) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n hn hs
  let C := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
    p ^ n.factorization p
  let S := n.primeFactors.filter (fun q => ¬ Even (n.factorization q))
  let L := ∏ q ∈ S, (1 + q)
  let T := ∏ q ∈ S, ((1 + q ^ n.factorization q) / (1 + q))
  have fac : L * T = ∏ q ∈ S, (1 + q ^ n.factorization q) := by
    unfold L T
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    have ho := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hq).2
    have hd : 1 + q ∣ 1 + q ^ n.factorization q := by
      simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow 1 q
    rw [Nat.mul_comm, Nat.div_mul_cancel hd]
  have hC : 0 < C := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  change Nat.gcd C (∏ q ∈ S, (1 + q ^ n.factorization q)) ≤ A * B
  rw [← fac]
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left L hC)
    (Nat.gcd_pos_of_pos_left T hC)) (gcd_mul_dvd_mul_gcd C L T)).trans
      (Nat.mul_le_mul (hA n hn hs) (hB n hn hs))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R3_H2_R2
