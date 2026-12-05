import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R6.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R6.H1.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2
open scoped Classical

def H1 : Prop :=
  ∀ (a c u : ℕ) (S : Finset ℕ), Odd c → 0 < a →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
    u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
    (S.filter (fun p => ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q % 3 ≠ 1 ∧ q ∣ p + 1)).card ≤
      (c.primeFactors.card + (c + 1)) * c

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      (S.filter (fun p => (p % 3 = 1 ∧ ∃ r ∈ S, r % 3 = 1 ∧ r ∣ p + 1) ∧
        (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q % 3 = 1))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1.H2 := by
  classical
  intro exceptional smooth c hc hpow U hthree hmass
  obtain ⟨K, hK⟩ := smooth c hc hpow hthree hmass
  refine ⟨K + (c.primeFactors.card + (c + 1)) * c, ?_⟩
  intro a S ha hs hp eqn
  have h₁ := exceptional a c _ S hc (by omega) hp eqn
  have h₂ := hK a S ha hs hp eqn
  refine le_trans (Finset.card_le_card ?_)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add h₂ h₁))
  intro p h
  obtain ⟨hm, hlink⟩ := Finset.mem_filter.mp h
  by_cases clean : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q % 3 = 1
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hlink, clean⟩)
  · push_neg at clean
    obtain ⟨q, hq, hodd, hd, hres⟩ := clean
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, q, hq, hodd, hres, hd⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R2
