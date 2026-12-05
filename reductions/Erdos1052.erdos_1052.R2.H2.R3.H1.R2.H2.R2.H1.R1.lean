import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2

/-!
# Coprimality, prime-factorization reconstruction, and odd-prime cardinality cap (R1) for Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H1

We reduce `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H1` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Adjacent prime-power coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)`.
- `H2`: Prime-factorization product identity `∏ p ∈ n.primeFactors, p ^ n.factorization p = n`.
- `H3`: Odd-prime cardinality bound `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R2.H1` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R1

open scoped BigOperators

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
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
        ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
          let b := 2 ^ a * c
          let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
          5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
          u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
          ∀ p ∈ S, c + 1 < p → p ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ p - 1 →
            let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
            (∏ q ∈ M, q) ∣ 1 + p → M.card ^ 2 + 2 * M.card ≤ a + 1 →
            M.card ≤ L
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R2_H1_R1
