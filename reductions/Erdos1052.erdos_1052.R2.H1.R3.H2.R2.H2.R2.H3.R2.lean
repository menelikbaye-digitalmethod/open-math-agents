import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2

/-!
# Two-adic valuation laws for odd prime powers and Fermat-type seeds (R2) for Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R2.H3

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R2.H3` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Unit 2-adic valuation `(1 + p ^ e).factorization 2 = 1` when `Even e ∨ p % 4 = 1`.
- `H2`: Surplus 2-adic valuation `2 ≤ (1 + p ^ e).factorization 2` when `p % 4 = 3` and `Odd e`.
- `H3`: Oddness and zero 2-adic valuation of `1 + 2 ^ a` for `1 ≤ a`.
- `H4`: `Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R2.H3` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2_H3_R2

/-- Unit 2-adic valuation `(1 + p ^ e).factorization 2 = 1` when `Even e ∨ p % 4 = 1`. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1

/-- Surplus 2-adic valuation `2 ≤ (1 + p ^ e).factorization 2` when `p % 4 = 3` and `Odd e`. -/
def H2 : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2

/-- Oddness and zero 2-adic valuation of `1 + 2 ^ a` for `1 ≤ a`. -/
def H3 : Prop :=
  ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1) →
  (∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2) →
  (∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1)) →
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

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R2_H3_R2
