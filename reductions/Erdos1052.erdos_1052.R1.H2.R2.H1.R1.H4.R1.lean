import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1

/-!
# Seed odd-part divisibility and prime-support embedding for Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4

We reduce `Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4` into three steps:
- `H1`: `1 ≤ padicValNat 2 n`, `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`, and
  `Odd (2 ^ padicValNat 2 n + 1)`.
- `H2`: `(2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2` and `3 ≤ 2 ^ padicValNat 2 n + 1`.
- `H3`: target bound `padicValNat 2 n ≤ A` carrying these seed invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1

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
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    1 ≤ padicValNat 2 n → 3 ∈ n.primeFactors →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    3 ≤ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1.H4 := by
  intro h1 h2 h3
  obtain ⟨A, hA⟩ := h3
  refine ⟨A, ?_⟩
  intro n hn hnsq hodd h3n hq8
  dsimp only
  intro hrep ha1 h3mem hcnt hodd_dvd hcross
  obtain ⟨ha1', hseed, _⟩ := h1 n hn
  obtain ⟨hsub', h3ge⟩ := h2 n hn ha1' hseed
  exact hA n hn hnsq hodd h3n hq8 hrep ha1 h3mem hcnt hodd_dvd hcross hseed hsub' h3ge

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1
