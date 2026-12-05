import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2

/-!
# Seed odd-part divisibility and prime-support embedding for R2.H1.R3.H2.R2.H1

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1` into three steps:
- `H1`: `3 ≤ n.factorization 2`, `2 ^ a + 1 ∣ n / 2 ^ a`, and `9 ≤ 2 ^ a + 1`.
- `H2`: `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`, `Odd (2 ^ a + 1)`, and `n.factorization 2 = padicValNat 2 n`.
- `H3`: dyadic chain-start bound carrying seed odd-part divisibility and prime-support embedding.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3

/-- Lower bound `3 ≤ a`, seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`, and `9 ≤ 2 ^ a + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    3 ≤ n.factorization 2 ∧
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 ∧
    9 ≤ 2 ^ n.factorization 2 + 1

/-- Seed prime support embedding, oddness of `2 ^ a + 1`, and `n.factorization 2 = padicValNat 2 n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ≤ n.factorization 2 →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    Odd (2 ^ n.factorization 2 + 1) ∧
    n.factorization 2 = padicValNat 2 n

/-- Dyadic chain-start count bound carrying seed odd-part divisibility and prime-support embedding. -/
def H3 : Prop :=
  ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, A < r ^ n.factorization r) →
      3 ≤ n.factorization 2 →
      2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
      (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
      (P.filter (fun q => 4 ∣ q+1 ∧
        (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))).card ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2.H1 := by
  intro h1 h2 h3 c
  obtain ⟨A, hA⟩ := h3 c
  refine ⟨A, fun n hn => ?_⟩
  dsimp only
  intro h4 U hUR hc hord hne hcut
  obtain ⟨ha3, hseed, _⟩ := h1 n hn h4
  obtain ⟨hsub, _, _⟩ := h2 n hn ha3 hseed
  exact hA n hn h4 U hUR hc hord hne hcut ha3 hseed hsub

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3
