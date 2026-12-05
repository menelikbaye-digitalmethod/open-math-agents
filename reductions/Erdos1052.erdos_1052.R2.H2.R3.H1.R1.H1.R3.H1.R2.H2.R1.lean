import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R2.H2
-- Credit: @m-miyawaki-m

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ c a : ℕ, Odd c → 0 < a → ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
    ∀ q : ℕ, q.Prime → Odd q → ¬ q ∣ c →
      ¬ q^2 ∣ (1+2^a) * (∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r))

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∀ q : ℕ, q.Prime → Odd q → ¬ q ∣ c →
      ¬ q^2 ∣ (∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r))) →
    ∃ m K : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2^a+1 ∧ p % 12 = 1 ∧
        m * 2^(Nat.clog 2 p) < (m+1)*p ∧
        ((1+p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ¬ ((1+p)/2).Prime)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2.H2 := by
  intro external bound c hc powerful
  classical
  by_cases clean : ∀ q : ℕ, q.Prime → Odd q → ¬ q ∣ c →
      ¬ q^2 ∣ (∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r))
  · exact bound c hc powerful clean
  · refine ⟨1, 0, by decide, ?_⟩
    intro a S b u ha _ _ _ primes balance
    apply False.elim
    apply clean
    intro q hq odd outside divides
    exact external c a hc (by omega) S primes balance q hq odd outside
      (dvd_mul_of_dvd_right divides _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H2_R1
