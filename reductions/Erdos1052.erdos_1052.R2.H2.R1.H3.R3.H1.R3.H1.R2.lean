import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R3_H1_R2

open scoped Classical

def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 +
      (∏ p ∈ S, (1 + p)).factorization 2 = a + 1

def H2 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    2 * (S.filter (fun p => p % 8 = 7)).card + S.card ≤ a + 1

def H3 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    c.primeFactors.card + S.card ≤ a + 1

def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      u.factorization 2 + (∏ p ∈ S, (1 + p)).factorization 2 = a + 1 →
      2 * (S.filter (fun p => p % 8 = 7)).card + S.card ≤ a + 1 →
      c.primeFactors.card + S.card ≤ a + 1 →
      let M := S.filter (fun p => 3 < p ∧ ordCompl[2] (1 + p) = 1)
      M.card ^ 2 + 2 * M.card ≤ a + 1 →
      M.card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R3.H1 := by
  intro h1 h2 h3 hmain c hcodd hc2 hce0
  obtain ⟨K, hcore⟩ := hmain c hcodd hc2 hce0
  refine ⟨K, ?_⟩
  intro a S b u ha hx1 hx2 hS heq
  exact hcore a S ha hx1 hx2 hS heq (h1 c a S hcodd ha hS heq) (h2 c a S hcodd ha hS heq) (h3 c a S hcodd ha hS heq)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R3_H1_R2
