import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H1_R1
import Mathlib.NumberTheory.Multiplicity

-- Reduction Erdos1052.erdos_1052.R4.H2.R1.H1.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R4.H2.R1.H1.R2.H1.R1.H1
-- Credit: @Alewawa

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H1_R1_H1_R1

/-- Uniform bound on the number of components contributing a factor of three. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => 3 ∣ 1 + p ^ n.factorization p)).card ≤ C

/-- Uniform bound on the valuation of the base plus one for contributing components. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 3 ∣ 1 + p ^ n.factorization p →
      (p + 1).factorization 3 ≤ B

/-- Uniform bound on the valuation of the exponent for contributing components. -/
def H3 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 3 ∣ 1 + p ^ n.factorization p →
      (n.factorization p).factorization 3 ≤ E

private theorem componentValuation {p e : ℕ} (hdiv : 3 ∣ 1 + p ^ e) :
    (1 + p ^ e).factorization 3 = (p + 1).factorization 3 + e.factorization 3 := by
  have hmod : p ^ e % 3 = 2 := by omega
  have hpow := Nat.pow_mod p e 3
  have hpmod : p % 3 = 2 := by
    have he : e ≠ 0 := by
      rintro rfl
      simp at hmod
    rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
    · rw [h, zero_pow he] at hpow
      omega
    · rw [h, one_pow] at hpow
      omega
    · exact h
  have hodd : Odd e := by
    rcases Nat.even_or_odd e with ⟨k, rfl⟩ | hodd
    · rw [← two_mul, pow_mul, Nat.pow_mod (p ^ 2) k 3, Nat.pow_mod p 2 3, hpmod] at hmod
      norm_num at hmod
    · exact hodd
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hbase : 3 ∣ p + 1 := by omega
  have hnotdiv : ¬ 3 ∣ p := by omega
  simpa only [Nat.factorization_def _ Nat.prime_three, one_pow, add_comm 1] using
    padicValNat.pow_add_pow (p := 3) (x := p) (y := 1) (by decide : Odd 3) hbase hnotdiv hodd

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨C, hC⟩ ⟨B, hB⟩ ⟨E, hE⟩
  refine ⟨C * (B + E), fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p => 3 ∣ 1 + p ^ n.factorization p)
  let w := fun p : ℕ => (1 + p ^ n.factorization p).factorization 3
  have hsum : n.factorization 3 = ∑ p ∈ n.primeFactors, w p := by
    have h := congrArg (fun m : ℕ => m.factorization 3)
      (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
    change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 =
      (2 * n).factorization 3 at h
    rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by decide), zero_add] at h
    exact h.symm
  have hfilter : (∑ p ∈ n.primeFactors, w p) = ∑ p ∈ S, w p := by
    dsimp only [S]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hd
    · rfl
    · exact Nat.factorization_eq_zero_of_not_dvd hd
  calc
    n.factorization 3 = ∑ p ∈ S, w p := hsum.trans hfilter
    _ ≤ ∑ _p ∈ S, (B + E) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp hp
      change (1 + p ^ n.factorization p).factorization 3 ≤ B + E
      rw [componentValuation hd]
      exact Nat.add_le_add (hB n hn p hmem hd) (hE n hn p hmem hd)
    _ = S.card * (B + E) := by simp
    _ ≤ C * (B + E) := Nat.mul_le_mul_right _ (hC n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H1_R1_H1_R1
