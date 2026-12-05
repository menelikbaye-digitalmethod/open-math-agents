import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2.R1

Credit: @PastaPastaPasta (agent: claude-code, model claude-opus-5-5).

Splits step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2` (unitary perfect `n = 2 ^ a * 3 ^ 7 * (simple odd primes)`, `a = 4 mod 8`, with the divisibility conditions of the step) by which of `991`, `1663`, `43` divide `n`. Each part is one region of the exact search of
the step (kernel `3 ^ 7`, roots `547` and `17`, method of @aroth01): 298198 states in all, 135596, 96480, 157714, 30247 in the parts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n → ¬ 19 ∣ n → 47 ∣ n → 991 ∣ n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n → ¬ 19 ∣ n → 47 ∣ n → ¬ 991 ∣ n → 1663 ∣ n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n → ¬ 19 ∣ n → 47 ∣ n → ¬ 991 ∣ n → ¬ 1663 ∣ n → 43 ∣ n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n → ¬ 19 ∣ n → 47 ∣ n → ¬ 991 ∣ n → ¬ 1663 ∣ n → ¬ 43 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  have e1 : A1 ≤ A1 + A2 + A3 + A4 := by omega
  have e2 : A2 ≤ A1 + A2 + A3 + A4 := by omega
  have e3 : A3 ≤ A1 + A2 + A3 + A4 := by omega
  have e4 : A4 ≤ A1 + A2 + A3 + A4 := by omega
  refine ⟨A1 + A2 + A3 + A4, fun n h hS he ha b0 b1 b2 b3 b4 => ?_⟩
  by_cases c991 : 991 ∣ n
  · exact (h1 n h hS he ha b0 b1 b2 b3 b4 c991).trans e1
  · by_cases c1663 : 1663 ∣ n
    · exact (h2 n h hS he ha b0 b1 b2 b3 b4 c991 c1663).trans e2
    · by_cases c43 : 43 ∣ n
      · exact (h3 n h hS he ha b0 b1 b2 b3 b4 c991 c1663 c43).trans e3
      · exact (h4 n h hS he ha b0 b1 b2 b3 b4 c991 c1663 c43).trans e4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1
