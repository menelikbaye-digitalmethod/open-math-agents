import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2
-- Credit: @sauronsoul-bit

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ {n : ℕ}, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    23 ∣ n → ¬ 11 ∣ n →
    ∃ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3, 5, 7, 11, 13, 17, 19, 23, 103, 617, 398581} : Finset ℕ)) ∧
      17 ≤ padicValNat 2 n ∧
      (2 ^ padicValNat 2 n + 1) * 2 ^ 18 * ∏ p ∈ Q, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * 3 ^ 8 * 23 * ∏ p ∈ Q, p ∧
      (∑ p ∈ Q, (p + 1).factorization 3) ≤ 8

def H2 : Prop :=
  ∀ {a : ℕ} {Q : Finset ℕ},
    (∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3, 5, 7, 11, 13, 17, 19, 23, 103, 617, 398581} : Finset ℕ)) →
    17 ≤ a →
    (2 ^ a + 1) * 2 ^ 18 * ∏ p ∈ Q, (p + 1) = 2 ^ (a + 1) * 3 ^ 8 * 23 * ∏ p ∈ Q, p →
    (∑ p ∈ Q, (p + 1).factorization 3) ≤ 8 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 4, 16} : Finset ℕ), a % (2 * d) ≠ d) →
    (∀ d ∈ ({9, 11, 13, 15, 17, 19, 21, 41, 73, 88, 89, 107, 113, 136, 137, 159, 173, 181, 200,
        213, 227, 232, 233, 237, 239, 241, 248, 263, 271, 283, 293, 296, 301, 305, 309, 311, 327,
        329, 331, 337, 344, 367, 373, 381, 395, 397} : Finset ℕ),
      a % (2 * d) ≠ d) →
    False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2
  refine ⟨0, fun n hn hu h3 hd1 hd2 hd3 h23 h11 => ?_⟩
  obtain ⟨Q, hQ, ha, hbal, hbud⟩ := h1 hn hu h3 h23 h11
  exact (h2 hQ ha hbal hbud hd1 hd2 hd3).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1
