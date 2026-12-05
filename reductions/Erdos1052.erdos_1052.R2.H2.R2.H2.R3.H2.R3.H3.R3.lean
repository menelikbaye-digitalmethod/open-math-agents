import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3

/-!
# Three-adic parity laws and seed odd-part divisibility (R3) for Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3.H3

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3.H3` into four hypotheses (`H1`, `H2`, `H3` proved; `H4` open):
- `H1`: Characterization of `3 ∣ 1 + p ^ e` by `p % 3` and parity of `e`.
- `H2`: Three-adic valuation lower bound over any finite set `P` of bases.
- `H3`: Evenness `1 ≤ n.factorization 2` and seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`.
- `H4`: `Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R3.H3` equipped with `H1`, `H2`, and `H3`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R3

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

/-- Characterization of `3 ∣ 1 + p ^ e` by `p % 3` and parity of `e`. -/
def H1 : Prop :=
  ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- Three-adic valuation lower bound over any finite set `P` of bases. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Evenness `1 ≤ n.factorization 2` and seed odd-part divisibility `2 ^ a + 1 ∣ n / 2 ^ a`. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2

/-- Open core equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  (∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2) →
  (
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
        ∀ A : Finset ℕ, A ⊆ Finset.Icc 3 (4096 * (Ω c + 1)) → 4 ≤ A.card →
        ∃ Y M K : ℕ, c ≤ Y ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
          let b := 2 ^ a * c
          let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
          5 ≤ a → S.filter (· ≤ 4096 * (Ω c + 1)) = A → S ⊆ Finset.Icc 3 u →
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
          u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
          ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → M < min p r →
          ∀ T : Finset ℕ, T ⊆ S →
            (∀ t ∈ T, 1 ≤ (1 + t).factorization 2 ∧ Y < ordCompl[2] (1 + t) ∧
              Odd (ordCompl[2] (1 + t)) ∧
              2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) = 1 + t ∧
              ¬ ∃ v ∈ Finset.Icc 3 Y, v.Prime ∧ v ∣ 1 + t) →
            (∏ t ∈ T, ordCompl[2] (1 + t)) ∣ ∏ s ∈ S.filter (fun s => Y < s), s →
            T.card ≤ K
  )

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3.H3 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R3_H3_R3
