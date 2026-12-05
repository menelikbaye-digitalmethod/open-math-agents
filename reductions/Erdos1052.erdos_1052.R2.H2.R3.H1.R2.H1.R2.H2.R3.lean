import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2

/-!
# Three-adic parity laws and seed odd-part divisibility (R3) for Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H2

We reduce `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H2` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Characterization of `3 ∣ 1 + p ^ e` by `p % 3` and parity of `e`.
- `H2`: Three-adic valuation lower bound over any finite set `P` of bases.
- `H3`: Seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a` from the Euler-product equation.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2.H2` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R3

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2 hiding H1 H2 main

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

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H2_R3
