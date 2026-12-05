import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H2.R1.H1.R2.H2
-- Credit: @idyllize
-- Case split on the odd part m of a (m ≠ 1, m not prime): H1 covers m not squarefree
-- (some prime square divides m), H2 covers m squarefree with at least two prime factors.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, 1 < c → Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      ¬ Squarefree (a.divMaxPow 2) → S.card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, 1 < c → Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      Squarefree (a.divMaxPow 2) → 2 ≤ (a.divMaxPow 2).primeFactors.card → S.card ≤ K

lemma two_le_card_of_sq {m : ℕ} (h1 : m ≠ 1) (hp : ¬ m.Prime) (hsf : Squarefree m) :
    2 ≤ m.primeFactors.card := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact not_squarefree_zero hsf
  by_contra hlt
  push_neg at hlt
  interval_cases h : m.primeFactors.card
  · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h
    omega
  · obtain ⟨p, hpq⟩ := Finset.card_eq_one.mp h
    have hprod := Nat.prod_primeFactors_of_squarefree hsf
    rw [hpq, Finset.prod_singleton] at hprod
    have : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpq]; exact Finset.mem_singleton_self p)
    exact hp (hprod ▸ this)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R2.H2 := by
  intro h1 h2 c hc hodd hsq
  obtain ⟨K1, hK1⟩ := h1 c hc hodd hsq
  obtain ⟨K2, hK2⟩ := h2 c hc hodd hsq
  refine ⟨max K1 K2, ?_⟩
  intro a S
  dsimp only
  intro h5 h4 hS hpr heq hne hnp
  by_cases hsf : Squarefree (a.divMaxPow 2)
  · exact le_trans (hK2 a S h5 h4 hS hpr heq hsf (two_le_card_of_sq hne hnp hsf)) (le_max_right _ _)
  · exact le_trans (hK1 a S h5 h4 hS hpr heq hsf) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1
