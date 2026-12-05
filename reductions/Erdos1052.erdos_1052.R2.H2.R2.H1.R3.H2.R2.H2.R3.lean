import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R3

def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    S.card ≤ a + 1

def H2 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    2 ^ a + 1 ∣ c * (∏ p ∈ S, p)

def H3 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →
    (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1

def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < 2 * c →
    ¬ 5 ∣ c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      S.card ≤ a + 1 →
      2 ^ a + 1 ∣ c * (∏ p ∈ S, p) →
      (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 →
      a % 4 = 2 → 5 ∈ S →
      3 ≤ ((2 ^ a + 1).primeFactors \ c.primeFactors).card →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      5 < p → 5 < r → p % 4 = 1 → r % 4 = 1 →
      min p r ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2.H2 := by
  intro h1 h2 h3 hmain c hcodd hc2 hce0 hce1
  obtain ⟨B, hcore⟩ := hmain c hcodd hc2 hce0 hce1
  refine ⟨B, ?_⟩
  intro a S b u ha hx1 hx2 hS heq
  exact hcore a S ha hx1 hx2 hS heq (h1 c a S hcodd ha hS heq) (h2 c a S hcodd ha hS heq) (h3 c a S hcodd ha hS heq)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R3
