import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1

/-!
# Two-adic valuation laws for odd prime powers and Fermat-type seeds (R2) for Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2.R1.H3

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2.R1.H3` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Unit 2-adic valuation `(1 + p ^ e).factorization 2 = 1` when `Even e ∨ p % 4 = 1`.
- `H2`: Surplus 2-adic valuation `2 ≤ (1 + p ^ e).factorization 2` when `p % 4 = 3` and `Odd e`.
- `H3`: Oddness and zero 2-adic valuation of `1 + 2 ^ a` for `1 ≤ a`.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2.R1.H3` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1_H3_R2

open scoped BigOperators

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
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
        ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
          let b := 2 ^ a * c
          let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
          5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
          u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
          let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
          let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
          let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
          ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ f h q : ℕ, f ∈ S → h ∈ S → q ∈ S →
            Relation.ReflTransGen sole t f → largest f h →
            (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h q →
            6 * h ≤ 1 + f → q ≤ h → f ≤ t →
            ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → 2 * (p * r) ∣ 1 + q → min p r ≤ B
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R1_H3_R2
