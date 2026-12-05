import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3

/-!
# Rational abundancy extraction at `2` and simple-prime subcriticality for R2.H1.R1.H1.R3.H1

We reduce `Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1` into three steps:
- `H1`: `3 ≤ n.factorization 2`, exact rational abundancy factorization isolating `2 ^ a`, and
  lower bound `(16 / 9 : ℚ)` on `∏_{p ∈ n.primeFactors.erase 2} (1 + p ^ (-e_p))`.
- `H2`: strict upper bound `< 2` on both the odd abundancy product and `∏_{p ∈ S} (1 + (p : ℚ)⁻¹)`.
- `H3`: target seed bound carrying these rational abundancy bounds.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3

/-- `3 ≤ a`, exact rational abundancy factorization at `2 ^ a`, and lower bound `16 / 9`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    3 ≤ n.factorization 2 ∧
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (16 / 9 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

/-- Strict upper bound `< 2` on the odd abundancy product and on `∏_{p ∈ S} (1 + (p : ℚ)⁻¹)`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ≤ n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 ∧
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) < 2

/-- Target seed bound carrying rational abundancy bounds `16 / 9 ≤ prod < 2` and `∏_{p ∈ S} < 2`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card → 3 ≤ n.factorization 2 →
    (16 / 9 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) < 2 →
    (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p ≠ 1), p ^ z.factorization p) ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3.H1 := by
  intro h1 h2 h3
  obtain ⟨A, hB⟩ := h3
  refine ⟨A, ?_⟩
  intro n hn
  dsimp only
  intro hS
  obtain ⟨ha3, hrat, h16⟩ := h1 n hn hS
  obtain ⟨hlt2, hSlt2⟩ := h2 n hn ha3 hrat
  exact hB n hn hS ha3 h16 hlt2 hSlt2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3
