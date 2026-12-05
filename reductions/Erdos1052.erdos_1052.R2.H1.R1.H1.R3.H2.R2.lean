import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3

/-!
# Exact 2-adic valuation balance and seed-prime repeated-divisor property for R2.H1.R1.H1.R3.H2

We reduce `Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2` into three steps:
- `H1`: `3 ≤ n.factorization 2` and exact 2-adic valuation balance over `n.primeFactors.erase 2`.
- `H2`: `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`, `9 ≤ 2 ^ a + 1`, and every seed
  prime contributing to the target product satisfies `p ^ 2 ∣ n`.
- `H3`: target seed bound carrying these 2-adic and repeated-divisor invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2

/-- `3 ≤ a` and exact 2-adic valuation sum identity over `n.primeFactors.erase 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    3 ≤ n.factorization 2 ∧
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2

/-- Seed prime support embedding `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`, `9 ≤ 2 ^ a + 1`,
and `p ^ 2 ∣ n` for every active seed prime. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ≤ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    9 ≤ 2 ^ n.factorization 2 + 1 ∧
    ∀ p ∈ (2 ^ n.factorization 2 + 1).primeFactors, p ∣ (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)) → p ^ 2 ∣ n

/-- Target seed bound carrying exact 2-adic balance, seed support embedding, and `p ^ 2 ∣ n`. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let z := 2 ^ n.factorization 2 + 1
    let Q := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
    4 ≤ S.card → 3 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    z.primeFactors ⊆ n.primeFactors.erase 2 →
    (∀ p ∈ (2 ^ n.factorization 2 + 1).primeFactors, p ∣ (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)) → p ^ 2 ∣ n) →
    (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q), p) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨B, hB⟩ := h3
  refine ⟨B, ?_⟩
  intro n hn
  dsimp only
  intro hS
  obtain ⟨ha3, hsum2, _⟩ := h1 n hn hS
  obtain ⟨hsub, _, hp2⟩ := h2 n hn ha3
  exact hB n hn hS ha3 hsum2 hsub hp2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2
