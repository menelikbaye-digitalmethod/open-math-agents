import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R5.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R5.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R2

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → 5 ∣ c →
    ∀ t < c.factorization 5, ∃ K : ℕ, ∀ n : ℕ, Odd n → ¬ 5 ∣ n →
      let x := 4 ^ (5 ^ t * n)
      let V := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      3 ≤ 5 ^ t * n → ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 ((x + 1) * V) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) →
      t + 1 + V.factorization 5 + (∑ p ∈ S, (1 + p).factorization 5) = c.factorization 5 →
      ((x + 1) / 5 ^ (t + 1)) * V * (∏ p ∈ S, (1 + p)) =
        2 * x * (c / 5 ^ (t + 1)) * ∏ p ∈ S, p → S.card ≤ K

def H2 : Prop :=
  ∀ V : ℕ, 0 < V → ∀ d t K : ℕ, ∃ N : ℕ, ∀ n : ℕ, Odd n →
    let x := 4 ^ (5 ^ t * n)
    ∀ S : Finset ℕ, S.card ≤ K → (∀ p ∈ S, 0 < p) →
      ((x + 1) / 5 ^ (t + 1)) * V * (∏ p ∈ S, (1 + p)) =
        2 * x * d * ∏ p ∈ S, p → n ≤ N

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1.H2 := by
  intro cardBound finiteLength c hc powerful five t ht
  obtain ⟨K, hK⟩ := cardBound c hc powerful five t ht
  let V := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hV : 0 < V := Finset.prod_pos (fun _ _ => by positivity)
  obtain ⟨N, hN⟩ := finiteLength V hV (c / 5 ^ (t + 1)) t K
  refine ⟨N, ?_⟩
  intro n hn hfive
  dsimp only
  intro hm S hcard hsub hp hval heq
  exact hN n hn S (hK n hn hfive hm S hcard hsub hp hval heq)
    (fun p h => (hp p h).1.pos) heq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R2
