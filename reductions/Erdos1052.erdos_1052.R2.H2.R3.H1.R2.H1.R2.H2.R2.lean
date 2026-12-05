import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2

/-!
# Two-adic valuation laws for odd prime powers and Fermat-type seeds (R2) for Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H2

We reduce `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H2` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Unit 2-adic valuation `(1 + p ^ e).factorization 2 = 1` when `Even e ∨ p % 4 = 1`.
- `H2`: Surplus 2-adic valuation `2 ≤ (1 + p ^ e).factorization 2` when `p % 4 = 3` and `Odd e`.
- `H3`: Oddness and zero 2-adic valuation of `1 + 2 ^ a` for `1 ≤ a`.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H2` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2 hiding H1 H2 main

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
        ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
          ∀ a : ℕ, ∀ S : Finset ℕ,
          let b := 2^a*c
          let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
          5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
          (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
          u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
          (S.filter (fun p =>
            Odd ((1+p).factorization 2) ∧ p % 3 = 1 ∧
            (∃ q ∈ S, 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ ordCompl[2] (1+p) = q ∧
              ((1+p = 2*q ∧ p % 8 = 5 ∧ (p ∣ 2^a+1 → Even a)) ∨
               (8 ∣ 1+p ∧ p % 8 = 7 ∧ ¬ p ∣ 2^a+1 ∧ ∃ t ∈ S, p < t ∧ p ∣ 1+t))) ∧
            ∀ r ∈ T, ¬ r ∣ 1+p)).card ≤ B
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R2
