import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2

/-!
# Three-adic parity laws and seed odd-part divisibility (R3) for Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R2.H3

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R2.H3` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Characterization of `3 ∣ 1 + p ^ e` by `p % 3` and parity of `e`.
- `H2`: Three-adic valuation lower bound over any finite set `P` of bases.
- `H3`: Seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a` from the Euler-product equation.
- `H4`: `Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R2.H3` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2_H3_R3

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
    ∀ c A : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
        let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
        4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
          (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
          (R \ U).Nonempty → (∀ r ∈ R \ U, B < r ^ n.factorization r) →
          (P.filter (fun q => 4 ∣ q+1 ∧
            (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))).card ≤ A →
          (16 / 9 : ℚ) ≤
            (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) →
          (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ P, (1 + (p : ℚ)⁻¹)) < 2 →
          ∏ p ∈ P, (1 + p) < 2 * ∏ p ∈ P, p →
          (P.filter (fun q => (∑ r ∈ P, (q+1).factorization r) ≤ 1 ∧
            (∀ r ∈ U, ¬ r ∣ q+1) ∧ ∃ r ∈ R \ U, r ∣ q+1)).card ≤ B
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2_H3_R3
