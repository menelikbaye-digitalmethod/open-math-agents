import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2

open Finset

/-- The shifted product of the terminal primes consumes a divisor of the
unitary divisor sum supported away from all simple odd primes. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let T := S.filter (fun p => ∀ q ∈ (p + 1).primeFactors, q = 2 ∨ 2 ≤ n.factorization q)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ T, (p + 1)) ∣ 2 * n ∧
      Nat.Coprime (∏ p ∈ T, (p + 1)) (∏ q ∈ S, q)

/-- Bound how many distinct simple primes can simultaneously contribute
shifted factors to the part of twice n coprime to the simple odd primes. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    ∀ T ⊆ S, (∏ p ∈ T, (p + 1)) ∣ 2 * n →
      Nat.Coprime (∏ p ∈ T, (p + 1)) (∏ q ∈ S, q) → T.card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2.H1 := by
  rintro hs ⟨L, hL⟩
  refine ⟨L, ?_⟩
  intro n S hn hp ha hm
  obtain ⟨hd, hc⟩ := hs n hn
  exact hL n hn hp ha hm _ (filter_subset _ S) hd hc

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2
