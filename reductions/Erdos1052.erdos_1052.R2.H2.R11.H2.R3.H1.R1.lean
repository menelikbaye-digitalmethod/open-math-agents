import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1

/-- Count odd prime factors with multiplicity in the balance.
Each support successor with an odd factor uses at least one of the
available occurrences on the right. -/
def H1 : Prop :=
  ∀ (n A c a : ℕ) (S : Finset ℕ), Odd n → 0 < A → 0 < c →
    (∀ p ∈ S, p.Prime) →
    n*A*(∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p →
    n.primeFactors.card ≤ c.primeFactorsList.length +
      (S.filter (fun p => (1+p).primeFactors ⊆ {2})).card

/-- Uniformly bound the Mersenne primes in the squarefree support
of a balanced solution with fixed odd core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) →
      (2^a+1) * (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p →
      (S.filter (fun p => (1+p).primeFactors ⊆ {2})).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3.H1 := by
  intro count bound c hc hp he
  obtain ⟨L, hL⟩ := bound c hc hp he
  refine ⟨c.primeFactorsList.length + L, ?_⟩
  intro a S ha hs hS bal
  have ho : Odd (2^a+1 : ℕ) := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    exact ⟨2^b, by rw [pow_succ]; omega⟩
  exact (count _ _ c a S ho (Finset.prod_pos fun q _ => by positivity) hc.pos
    (fun p h => (hS p h).1) bal).trans
    (Nat.add_le_add_left (hL a S ha hs hS bal) _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R3_H1_R1
