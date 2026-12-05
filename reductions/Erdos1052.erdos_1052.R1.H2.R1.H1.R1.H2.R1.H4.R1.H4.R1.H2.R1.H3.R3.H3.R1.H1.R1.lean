import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1
-- Credit: @athenasgarden
-- Splits the step by the residue of a = padicValNat 2 n modulo 32. The step already
-- assumes a % 16 = 8 and 24 <= a, so a % 32 is 8 or 24 and no other case is possible.
-- The two classes are genuinely different problems. In the class a % 32 = 8 the
-- quotient a / 8 is 1 modulo 4, while in the class a % 32 = 24 it is 3 modulo 4, so
-- 2 ^ a + 1 is built from a different power of 2 ^ 32 in each class and the forced
-- prime divisors of 2 ^ a + 1, whose orders divide twice a but not a, sit in
-- different residue classes modulo 64. Sieving arguments that pin a through those
-- forced divisors therefore proceed differently in the two classes, and proving
-- the uniform bound in each class separately proves the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1

def H1 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → ¬ 19 ∣ n → 31 ∣ n →
    61 ∣ n → padicValNat 2 n % 32 = 8 → padicValNat 2 n ≤ A

def H2 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → ¬ 19 ∣ n → 31 ∣ n →
    61 ∣ n → padicValNat 2 n % 32 = 24 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hp hu hf ha16 ha24 h3 h5 h7 hn13 hn19 h31 h61 => ?_⟩
  by_cases hcase : padicValNat 2 n % 32 = 8
  · exact (h1 n hp hu hf ha16 ha24 h3 h5 h7 hn13 hn19 h31 h61 hcase).trans (le_max_left _ _)
  · have h24res : padicValNat 2 n % 32 = 24 := by omega
    exact (h2 n hp hu hf ha16 ha24 h3 h5 h7 hn13 hn19 h31 h61 h24res).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1
