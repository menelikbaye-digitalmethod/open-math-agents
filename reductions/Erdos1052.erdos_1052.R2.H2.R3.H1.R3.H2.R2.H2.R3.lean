import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2
import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R3

open scoped Classical
open scoped BigOperators

def H1 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H3 : Prop :=
  ∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 → 3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1

def H4 : Prop :=
  (∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  (∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n → (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1) →
  (∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 → 3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1) →
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
  (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
  u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
  let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
  ∀ r ∈ S, r ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
  let M := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧
  ∃ p ∈ S, p < r ∧ p ∣ 1 + r ∧ ordCompl[2] (1 + p) ≠ 1 ∧ q < p ∧ reaches p q)
  M.card ^ 2 + 2 * M.card ≤ a + 1 →
  M.card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2.H2 := by
  intro h1 h2 h3 h4
  exact h4 h1 h2 h3

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R3
