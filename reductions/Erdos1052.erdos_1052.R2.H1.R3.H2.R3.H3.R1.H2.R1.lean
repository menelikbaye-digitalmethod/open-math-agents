import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1

/-!
# Coprimality, unitary Euler-product identity, and odd-prime cardinality cap (R1) for Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R1.H2

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R1.H2` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Adjacent prime-power coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)`.
- `H2`: Euler-product identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
- `H3`: Odd-prime cardinality bound `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`.
- `H4`: `Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R1.H2` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R1

/-- Adjacent prime-power coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)`. -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Euler-product identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Odd-prime cardinality bound `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  (
    ∀ c : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
        (2 ^ n.factorization 2 + 1) ∣ n →
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
          n.factorization 2 + 1 →
        (∀ p ∈ n.primeFactors.erase 2, Even (n.factorization p) →
          (1 + p ^ n.factorization p).factorization 2 = 1) →
        let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
        ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
          (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
          3 ≤ n.factorization 2 → (R \ U).card + U.card + 3 ≤ n.factorization 2 →
          let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
          (∀ Y : ℕ, 3 ≤ Y → (∀ q ∈ R \ U, Y ^ 2 ≤ q ^ n.factorization q) →
            (2 : ℚ) ≤ w * (1 + 3 / (2 * (Y : ℚ) - 3))) →
          w < 2 → w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1_H2_R1
