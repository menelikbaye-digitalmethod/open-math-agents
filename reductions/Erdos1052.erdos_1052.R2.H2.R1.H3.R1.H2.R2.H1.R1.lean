import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2

/-!
# Coprimality, prime-factorization reconstruction, and odd-prime cardinality cap (R1) for Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H1

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H1` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Adjacent prime-power coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)`.
- `H2`: Prime-factorization product identity `∏ p ∈ n.primeFactors, p ^ n.factorization p = n`.
- `H3`: Odd-prime cardinality bound `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H1` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1

open scoped BigOperators Classical

/-- Adjacent prime-power coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)`. -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Prime-factorization product identity `∏ p ∈ n.primeFactors, p ^ n.factorization p = n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n

/-- Odd-prime cardinality bound `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, p ^ n.factorization p = n) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  (
    ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
        2 ≤ d.primeFactors.card →
        (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
          2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
        {a : ℕ | max 5 k ≤ a ∧ d ≤ a ∧ ordCompl[2] a = 1 ∧ Nat.Coprime (2 ^ a + 1) d ∧
          ∃ T : Finset ℕ,
            (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
            (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) ∧
            (∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k) ∧
            2 ^ a + 1 = ∏ q ∈ T.filter (fun q => q ∣ 2 ^ a + 1), q ∧
            (∀ q ∈ T, q ∣ 2 ^ a + 1 → ∀ p ∈ T, ¬ q ∣ 1 + p)}.Finite
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R1
