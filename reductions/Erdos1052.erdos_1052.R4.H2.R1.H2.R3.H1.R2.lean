import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R4.H2.R1.H2.R3.H1.R2 of step Erdos1052.erdos_1052.R4.H2.R1.H2.R3.H1
-- Credit: @Alewawa

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R2

open scoped BigOperators

/-- Uniform bound on the number of prime powers that contribute to the valuation at three. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card ≤ C

/-- Uniform bound on the valuation of the shifted prime in each contributing power. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q % 3 = 2 → Odd (n.factorization q) →
      (q + 1).factorization 3 ≤ A

/-- Uniform bound on the valuation of the exponent in each contributing power. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q % 3 = 2 → Odd (n.factorization q) →
      (n.factorization q).factorization 3 ≤ B

private lemma factorization_three_one_add_pow (q e : ℕ) :
    (1 + q ^ e).factorization 3 =
      if q % 3 = 2 ∧ Odd e then (q + 1).factorization 3 + e.factorization 3 else 0 := by
  split_ifs with h
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hdiv : 3 ∣ q + 1 := by omega
    have hnot : ¬ 3 ∣ q := by omega
    simpa only [Nat.factorization_def _ Nat.prime_three, one_pow, Nat.add_comm 1] using
      (padicValNat.pow_add_pow (y := 1) (by decide : Odd 3) hdiv hnot h.2)
  · apply Nat.factorization_eq_zero_of_not_dvd
    have hpow : q ^ e % 3 ≤ 1 := by
      by_cases hq : q % 3 = 2
      · have he : ¬ Odd e := fun ho => h ⟨hq, ho⟩
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp he
        have hsq : q ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hq]
        rw [hk, ← two_mul, pow_mul, Nat.pow_mod, hsq]
        simp
      · have hq' : q % 3 = 0 ∨ q % 3 = 1 := by omega
        rw [Nat.pow_mod]
        rcases hq' with hq' | hq'
        · rw [hq']
          cases e <;> simp
        · simp [hq']
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3.H1 := by
  rintro ⟨C, hC⟩ ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨C * (A + B), fun n hn => ?_⟩
  have hbalance := congrArg (fun m : ℕ => m.factorization 3)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add] at hbalance
  rw [← hbalance]
  calc
    _ ≤ ∑ q ∈ n.primeFactors,
        (if q % 3 = 2 ∧ Odd (n.factorization q) then A + B else 0) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [factorization_three_one_add_pow]
      split_ifs with h
      · exact Nat.add_le_add (hA n hn q hq h.1 h.2) (hB n hn q hq h.1 h.2)
      · exact le_rfl
    _ ≤ C * (A + B) := by
      rw [← Finset.sum_filter]
      simpa using Nat.mul_le_mul_right (A + B) (hC n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R2
