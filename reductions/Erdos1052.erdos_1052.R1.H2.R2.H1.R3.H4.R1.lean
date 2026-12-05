import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3

/-!
# Seed odd-part divisibility and prime-support embedding for Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4

We reduce `Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4` into three steps:
- `H1`: `1 ≤ padicValNat 2 n`, `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`, and
  `Odd (2 ^ padicValNat 2 n + 1)`.
- `H2`: `(2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2` and `3 ≤ 2 ^ padicValNat 2 n + 1`.
- `H3`: target bound `padicValNat 2 n ≤ A` carrying these seed invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1

/-- `1 ≤ a`, seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`, and `Odd (2 ^ a + 1)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧
    Odd (2 ^ padicValNat 2 n + 1)

/-- Seed prime support embedding `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2` and `3 ≤ 2 ^ a + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    3 ≤ 2 ^ padicValNat 2 n + 1

/-- Uniform bound on `padicValNat 2 n` carrying seed odd-part divisibility and prime embedding. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 3 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (3 ≤ padicValNat 2 n →
      (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    3 ≤ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H4 := by
  intro h1 h2 h3
  obtain ⟨A, hA⟩ := h3
  refine ⟨A, ?_⟩
  intro n hn hnsq hodd h3n hq8 hrat hsub hcard h43
  obtain ⟨ha1', hseed, _⟩ := h1 n hn
  obtain ⟨hsub', h3ge⟩ := h2 n hn ha1' hseed
  exact hA n hn hnsq hodd h3n hq8 hrat hsub hcard h43 hseed hsub' h3ge

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1
