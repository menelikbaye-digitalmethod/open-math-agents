import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1

/-!
# Two-adic valuation laws for odd prime powers and Fermat-type seeds (R2) for Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Unit 2-adic valuation `(1 + p ^ e).factorization 2 = 1` when `Even e ∨ p % 4 = 1`.
- `H2`: Surplus 2-adic valuation `2 ≤ (1 + p ^ e).factorization 2` when `p % 4 = 3` and `Odd e`.
- `H3`: Oddness and zero 2-adic valuation of `1 + 2 ^ a` for `1 ≤ a`.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R2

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
    ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
        ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
          let b := 2 ^ a * c
          let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
          5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
          (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
          u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
          ∀ t q p r : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S →
          p ≠ r → p < q → r < q → q < t →
          ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
          (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
          (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
          1 + t = 2 ^ (1 + t).factorization 2 * q → p * r ∣ 1 + q →
          min p r ≤ B
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R2
