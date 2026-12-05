import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3

/-!
# Seed odd-part divisibility and prime-support embedding for Erdos1052.erdos_1052.R2.H1.R2.H2.R3.H3

We reduce `Erdos1052.erdos_1052.R2.H1.R2.H2.R3.H3` into three steps:
- `H1`: `3 ≤ n.factorization 2`, `2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2`,
  and `9 ≤ 2 ^ n.factorization 2 + 1`.
- `H2`: `(2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2`,
  `Odd (2 ^ n.factorization 2 + 1)`, and `n.factorization 2 = padicValNat 2 n`.
- `H3`: target bound carrying seed odd-part divisibility and prime support embedding.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R1

/-- Lower bound `3 ≤ a`, seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`, and `9 ≤ 2 ^ a + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    3 ≤ n.factorization 2 ∧
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 ∧
    9 ≤ 2 ^ n.factorization 2 + 1

/-- Seed prime support embedding `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`, oddness
of `2 ^ a + 1`, and identification `n.factorization 2 = padicValNat 2 n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ≤ n.factorization 2 →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    Odd (2 ^ n.factorization 2 + 1) ∧
    n.factorization 2 = padicValNat 2 n

/-- Target bound carrying seed odd-part divisibility, prime support embedding, and `9 ≤ 2 ^ a + 1`. -/
def H3 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    9 ≤ 2 ^ n.factorization 2 + 1 →
    ∀ p ∈ R, n.factorization p ≤ E

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3.H3 := by
  intro h1 h2 h3
  obtain ⟨E, hB⟩ := h3
  refine ⟨E, ?_⟩
  intro n hn
  dsimp only
  intro h4 ha1 hsum2 heven hmod3 hwt
  obtain ⟨ha3', hseed, h9⟩ := h1 n hn h4
  obtain ⟨hsub, _, _⟩ := h2 n hn ha3' hseed
  exact hB n hn h4 ha1 hsum2 heven hmod3 hwt hseed hsub h9

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R1
