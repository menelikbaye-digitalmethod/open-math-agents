import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R6.H2.R1.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R6.H2.R1.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2

/-- Extract the half-order modulo q and the odd multiplier of the exponent. -/
def H1 : Prop :=
  ∀ q r e : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + r ^ e →
    ∃ d : ℕ, 2 * d ∣ q - 1 ∧ q ∣ 1 + r ^ d ∧ (∀ j < d, ¬ q ∣ 1 + r ^ j) ∧ ∃ k : ℕ, e = d * (2 * k + 1)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, r ≠ s →
    ∀ d f : ℕ, 2 * d ∣ q - 1 → 2 * f ∣ q - 1 →
      q ∣ 1 + r ^ d → q ∣ 1 + s ^ f →
      (∀ j < d, ¬ q ∣ 1 + r ^ j) → (∀ j < f, ¬ q ∣ 1 + s ^ j) →
      (∃ k : ℕ, n.factorization r = d * (2 * k + 1)) →
      (∃ k : ℕ, n.factorization s = f * (2 * k + 1)) →
      (d = 1 ∨ f = 1) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, r ≠ s →
    ∀ d f : ℕ, 2 * d ∣ q - 1 → 2 * f ∣ q - 1 →
      q ∣ 1 + r ^ d → q ∣ 1 + s ^ f →
      (∀ j < d, ¬ q ∣ 1 + r ^ j) → (∀ j < f, ¬ q ∣ 1 + s ^ j) →
      (∃ k : ℕ, n.factorization r = d * (2 * k + 1)) →
      (∃ k : ℕ, n.factorization s = f * (2 * k + 1)) →
      d ≠ 1 → f ≠ 1 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1.H3 := by
  rintro extract ⟨A, low⟩ ⟨B, high⟩
  refine ⟨max A B, ?_⟩
  intro n hn hc q hq hodd r hr s hs hrs h
  obtain ⟨d, hd, hrd, hminr, he⟩ := extract q r _ hq hodd (h.trans (Nat.gcd_dvd_left _ _))
  obtain ⟨f, hf, hsf, hmins, hg⟩ := extract q s _ hq hodd (h.trans (Nat.gcd_dvd_right _ _))
  by_cases hlin : d = 1 ∨ f = 1
  · exact (low n hn hc q hq hodd r hr s hs hrs d f hd hf hrd hsf hminr hmins he hg hlin).trans (le_max_left _ _)
  · exact (high n hn hc q hq hodd r hr s hs hrs d f hd hf hrd hsf hminr hmins he hg
      (fun h => hlin (Or.inl h)) (fun h => hlin (Or.inr h))).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R2
