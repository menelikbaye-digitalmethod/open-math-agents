import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R1

/- For each j from 2 through e+1, a primitive prime divisor of
   2^(2*b*q^j)-1 has order 2*b*q^j. It divides the plus factor at
   the top of the tower. These orders are distinct and exceed six. -/
def H1 : Prop :=
  ∀ b q e : ℕ, q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    e ≤ ((2 ^ (q ^ (e + 1) * b) + 1).primeFactors.filter
      (fun p => q ^ 2 ∣ p - 1)).card

/- Count only the primes in the specified residue class dividing the
   shifted power of two at a realized exponent. -/
def H2 : Prop :=
  ∀ b q : ℕ, q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∃ k : ℕ, padicValNat 2 n = q ^ (k + 1) * b) →
      ((2 ^ (padicValNat 2 n) + 1).primeFactors.filter
        (fun p => q ^ 2 ∣ p - 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1.H2 := by
  intro growth support b q
  by_cases h : q ∈ (2 ^ b + 1).primeFactors ∧ ¬ q ∣ b
  · obtain ⟨C, bound⟩ := support b q h.1 h.2
    refine ⟨C, ?_⟩
    intro e n _ _ hn ha
    have upper := bound n hn ⟨e, ha⟩
    rw [ha] at upper
    exact (growth b q e h.1 h.2).trans upper
  · exact ⟨0, fun _ _ hq hb => False.elim (h ⟨hq, hb⟩)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R1
