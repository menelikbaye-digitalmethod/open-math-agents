import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2

/-!
# Three-adic parity laws and seed odd-part divisibility (R3) for Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H1

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H1` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Characterization of `3 ∣ 1 + p ^ e` by `p % 3` and parity of `e`.
- `H2`: Three-adic valuation lower bound over any finite set `P` of bases.
- `H3`: Seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a` from the Euler-product equation.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R2.H1` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R3

open scoped BigOperators Classical

/-- Characterization of `3 ∣ 1 + p ^ e` by `p % 3` and parity of `e`. -/
def H1 : Prop :=
  ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- Three-adic valuation lower bound over any finite set `P` of bases. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a` from the Euler-product equation. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n.factorization 2 → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ n : ℕ, 1 ≤ n.factorization 2 → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2) →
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

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H1_R3
