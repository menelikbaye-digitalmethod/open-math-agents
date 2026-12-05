import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3

/-!
# Rational abundancy extraction at `2` and odd-part support bounds for R1.H2.R1.H1.R3.H2

We reduce `Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2` into three steps:
- `H1`: `1 ≤ padicValNat 2 n`, exact rational abundancy factorization isolating `2 ^ a`, and
  lower bound `(4 / 3 : ℚ)` on the odd prime abundancy product.
- `H2`: `S.Nonempty`, `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`, and strict upper bound
  `< 2` on the odd prime abundancy product.
- `H3`: uniform bound `padicValNat 2 n ≤ A₂` carrying these rational and support invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3

/-- `1 ≤ a`, exact rational abundancy factorization at `2 ^ a`, and lower bound `4 / 3` on the
odd prime-power abundancy product. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)

/-- Nonemptiness of `S`, Fermat-divisor prime embedding `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`,
and strict upper bound `< 2` on the odd abundancy product. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    1 ≤ padicValNat 2 n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    S.Nonempty ∧
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) < 2

/-- Uniform bound on `padicValNat 2 n` carrying rational abundancy bounds `4 / 3 ≤ prod < 2`,
`S.Nonempty`, and Fermat prime embedding. -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    1 ≤ padicValNat 2 n →
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) < 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨A₂, hA⟩ := h3
  refine ⟨A₂, fun n hn hnsq S hS hnot hdec hsq hsimp hdvd => ?_⟩
  obtain ⟨ha1, hrat, h43⟩ := h1 n hn
  obtain ⟨hSne, hsub, hlt2⟩ := h2 n hn hnsq ha1 S hS hrat
  exact hA n hn hnsq S hS hnot hdec hsq hsimp hdvd ha1 h43 hlt2 hSne hsub

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3
